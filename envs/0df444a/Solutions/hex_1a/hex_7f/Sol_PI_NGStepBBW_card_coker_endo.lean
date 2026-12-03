-- Prove2me | solution 1 for PI.NGStepBBW.card_coker_endo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:51:23.542208+00:00
-- url     : https://prove2.me/submissions/8b7f2ca7-0153-4b79-b9f9-28f0c97aaaa9

import Mathlib
import Definitions.hex_23.hex_35.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SmithMat
import Definitions.hex_ae.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_MatIdxB
import Theorems.hex_a3.hex_33.Thm_PI_NGStepBBW_card_coker_matrix
import Theorems.hex_81.hex_a8.Thm_PI_SmithWork_blk_succ_succ
import Theorems.hex_2d.hex_c0.Thm_PI_SmithWork_blk_succ_zero
import Theorems.hex_6c.hex_6a.Thm_PI_SmithWork_blk_zero_succ
import Theorems.hex_8d.hex_8c.Thm_PI_SmithWork_blk_zero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.SmithWork.blk_succ_succ
attribute [local simp] PI.SmithWork.blk_succ_zero
attribute [local simp] PI.SmithWork.blk_zero_succ
attribute [local simp] PI.SmithWork.blk_zero_zero



set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NGStepBBW
namespace PI.NGStepBBW
theorem _root_.solution {R N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
    (ψ : N →ₗ[R] N) (hψ : LinearMap.det ψ ≠ 0) :
    Nat.card (N ⧸ LinearMap.range ψ) = Nat.card (R ⧸ Ideal.span {LinearMap.det ψ}) := by
  let b := Module.finBasis R N
  have hdet : (LinearMap.toMatrix b b ψ).det = LinearMap.det ψ := LinearMap.det_toMatrix b ψ
  have hsq : (b.equivFun : N →ₗ[R] (Fin (Module.finrank R N) → R)) ∘ₗ ψ =
      (LinearMap.toMatrix b b ψ).mulVecLin ∘ₗ (b.equivFun : N →ₗ[R] (Fin (Module.finrank R N) → R)) := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_apply, Matrix.mulVecLin_apply]
    exact (LinearMap.toMatrix_mulVec_repr b b ψ x).symm
  have hmap : (LinearMap.range ψ).map (b.equivFun : N →ₗ[R] (Fin (Module.finrank R N) → R)) =
      LinearMap.range (LinearMap.toMatrix b b ψ).mulVecLin := by
    rw [← LinearMap.range_comp, hsq, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  rw [Nat.card_congr (Submodule.Quotient.equiv _ _ b.equivFun hmap).toEquiv,
    card_coker_matrix _ (LinearMap.toMatrix b b ψ) (by rw [hdet]; exact hψ), hdet]
end PI.NGStepBBW
