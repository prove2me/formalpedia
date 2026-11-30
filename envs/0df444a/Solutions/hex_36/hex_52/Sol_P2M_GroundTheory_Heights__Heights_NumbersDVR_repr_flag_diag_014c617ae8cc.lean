-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_repr_flag_diag_014c617ae8cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:10:22.740966+00:00
-- url     : https://prove2.me/submissions/dc3b9836-6bef-4a8e-92cb-0ad952a87b76

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Theorems.hex_d5.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_repr_flag_inv_2fc3e8f8923d
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {Ω : Type*} [Field Ω] {N : ℕ} {E : Type*} [AddCommGroup E] [Module Ω E] {Φ : Type*} [Field Φ]
  [Algebra Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (w w' : Module.Basis (Fin N) Ω E) (hsame : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0)
    (k : Fin N) : w.repr (w' k) k * w'.repr (w k) k = 1 := by
  classical
  have hAB : w.toMatrix w' * w'.toMatrix w = 1 := w.toMatrix_mul_toMatrix_flip w'
  have h := congrFun (congrFun hAB k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single k] at h
  · simpa only [Module.Basis.toMatrix_apply] using h
  · intro i _ hik
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · rw [Module.Basis.toMatrix_apply, hsame i k hlt, zero_mul]
    · rw [Module.Basis.toMatrix_apply (e := w'), repr_flag_inv w w' hsame k i hgt, mul_zero]
  · simp
end GroundTheory.Heights₂.Heights.NumbersDVR
