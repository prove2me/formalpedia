-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.IotaMu_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:49.770635+00:00
-- url     : https://prove2.me/submissions/e4910f2a-f0d5-4b7c-9a4d-c0c61406fca2

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_9a.hex_07.Thm_Formalism_CohomologicalDescent_Symmetrization_perm_sum_over_perms_eq
import Theorems.hex_b0.hex_eb.Thm_Formalism_CohomologicalDescent_Symmetrization_content_surjective
import Theorems.hex_26.hex_8e.Thm_Formalism_CohomologicalDescent_Symmetrization_norm_apply_eq_mfact_smul
import Theorems.hex_ea.hex_08.Thm_Formalism_CohomologicalDescent_Symmetrization_norm_toSym_eq_sum_perm
import Theorems.hex_e0.hex_22.Thm_Formalism_CohomologicalDescent_Symmetrization_isAddTorsionFree_of_charZero_module
import Theorems.hex_a7.hex_e5.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_norm_toSym_eq_factorial_smul
import Theorems.hex_2b.hex_ff.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphyProduct_norm_toSym_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (h2 : AAComm) (h3 : MuEquivariant) (h4 : WordSpec) (h5 : Iteration) : IotaMu := by
  intro k V P R _ _ _ _ _ _ _ _ S n z m
  have := isAddTorsionFree_of_charZero_module k (V := V)
  obtain ⟨h, rfl⟩ := content_surjective m
  unfold HidaSetting.iota
  rw [(h4 k V P R S n h).2]
  have hinv : ∀ σ, perm k σ (NmS k (toSym k z)) = NmS k (toSym k z) := by
    intro σ; rw [norm_toSym_eq_sum_perm]; exact perm_sum_over_perms_eq z σ
  have h6 := h5 k V P R S n h (NmS k (toSym k z)) hinv
  rw [symMap_norm_toSym_eq_factorial_smul h3, map_nsmul, jucysMurphyProduct_norm_toSym_comm h2, norm_apply_eq_mfact_smul] at h6
  have h7 := nsmul_right_injective (Nat.factorial_ne_zero n) h6
  rw [h7, Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀, one_smul]
  unfold mfact
  exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ => Nat.factorial_ne_zero _)
end Formalism.CohomologicalDescent.Symmetrization
