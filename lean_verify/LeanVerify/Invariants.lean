import LeanVerify.Transitions
namespace LeanVerify
def courtSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= courtMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
