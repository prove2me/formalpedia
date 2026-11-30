-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscBound.norm_det_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:45:46.848383+00:00
-- url     : https://prove2.me/submissions/c62fc778-a0f8-41f8-afce-2c6f0cbfe617

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.OscBound
open GlobalTheory.RealWeil.Osc GlobalTheory.RealWeil.UnitaryOsc
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Mem.Lift.OscBound
theorem _root_.solution (T : (ι → ι → ℂ) →L[ℝ] (ι → ι → ℂ)) (C : ι → ι → ℂ) :
    ∃ K : ℝ, ∀ M : ι → ι → ℂ, ‖(Matrix.of (T M + C)).det‖ ≤ K * (1 + ∑ i, ∑ j, ‖M i j‖) ^ Fintype.card ι := by
  refine ⟨(Fintype.card ι).factorial * (‖T‖ + ‖C‖) ^ Fintype.card ι, fun M => ?_⟩
  have hS : 0 ≤ ∑ i, ∑ j, ‖M i j‖ := by positivity
  have hM : ‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
    refine (pi_norm_le_iff_of_nonneg hS).2 fun i => (pi_norm_le_iff_of_nonneg hS).2 fun j => ?_
    exact (Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))
  have := Matrix.det_le (A := Matrix.of (T M + C)) (abv := NormedField.toAbsoluteValue ℂ)
    (x := (‖T‖ + ‖C‖) * (1 + ∑ i, ∑ j, ‖M i j‖)) fun i j => by
      change ‖(T M + C) i j‖ ≤ _
      refine ((norm_le_pi_norm ((T M + C) i) j).trans (norm_le_pi_norm (T M + C) i)).trans ?_
      refine (norm_add_le _ _).trans ?_
      have h1 := T.le_opNorm M
      have h2 := mul_le_mul_of_nonneg_left hM (norm_nonneg T)
      nlinarith [norm_nonneg T, norm_nonneg C, mul_nonneg (norm_nonneg C) hS]
  rw [nsmul_eq_mul, mul_pow, ← mul_assoc] at this
  exact this
end GlobalTheory.Mem.Lift.OscBound
