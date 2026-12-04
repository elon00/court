import LeanVerify.Correctness
namespace LeanVerify
def courtInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (courtMint courtInit 2 (2 * courtUnitCostWei)).isSome = true := by decide
example : courtMint { courtInit with locked := 2 } 1 courtUnitCostWei = none := by decide
example : courtAcceptOwner courtInit 0 = none := by decide
end LeanVerify
