-- Prove2me | solution 1 for NUS.CompressionState.promote_coreBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:24:22.529193+00:00
-- url     : https://prove2.me/submissions/1fe3ea4f-1c42-4612-be50-f6ce46174df5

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
theorem _root_.solution {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V) (T : Finset V)
    {M : ℤ} (hM : st.CoreBound M) : (st.promote T).CoreBound (M + 1) := by
  classical
  intro a
  rw [Fintype.sum_sum_type]
  simp_rw [st.promote_old_core_coord, st.promote_new_core_coord]
  have hnew : (∑ v : {v : V // v ∈ T},
      |if st.blocks.owner a = some v.1 then (1 : ℤ) else 0|) ≤ 1 := by
    rcases h : st.blocks.owner a with _ | w
    · simp
    · by_cases hw : w ∈ T
      · let wT : {v : V // v ∈ T} := ⟨w, hw⟩
        rw [Finset.sum_eq_single wT]
        · simp [wT]
        · intro v hv hvw
          have hvw' : v.1 ≠ w := by
            intro he
            apply hvw
            exact Subtype.ext he
          simp [hvw'.symm]
        · simp
      · have hne : ∀ v : {v : V // v ∈ T}, w ≠ v.1 := by
          intro v he
          subst w
          exact (hw v.2).elim
        simp [hne]
  exact add_le_add (hM a) hnew
end CompressionState
end NUS
