import LeanVerify.Invariants
namespace LeanVerify
theorem court_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : courtMint st amt val = none := by
  simp [courtMint, hLock]

theorem court_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * courtUnitCostWei) : courtMint st amt val = none := by
  unfold courtMint
  simp [Nat.not_le_of_lt hUnder]

theorem court_zero_owner_rejected (st : ContractState) :
    courtAcceptOwner st 0 = none := by
  simp [courtAcceptOwner]
end LeanVerify
