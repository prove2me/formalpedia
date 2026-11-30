-- Prove2me | solution 1 for NUS.CompressionState.promote_core_norm_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:50:56.120559+00:00
-- url     : https://prove2.me/submissions/74ad067f-2e34-4ceb-9690-5077d5d7bd7b

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace CompressionState
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) (r : Fin n → ℤ) :
    (∑ c : Sum C {v : V // v ∈ T},
        |(st.promote T).basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) =
      (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) +
        ∑ v : {v : V // v ∈ T},
          |st.basis.repr (Submodule.Quotient.mk r) (Sum.inr v.1)| := by
  rw [Fintype.sum_sum_type]
  simp
end CompressionState
end NUS
