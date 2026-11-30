-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscBound.isQuadOf_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:45:33.246871+00:00
-- url     : https://prove2.me/submissions/025d1bc8-2d3a-44d7-bef8-29203167b1ab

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
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
namespace GlobalTheory.Mem.Lift.OscBound
theorem _root_.solution (E : V ≃L[ℝ] V') {om : V' → V' → ℝ} {om' : V → V → ℝ} (hE : ∀ x y, om (E x) (E y) = om' x y)
    {X : V' → V'} {X' : V → V} (hX : ∀ v, E (X' v) = X (E v)) {κ : Type} [Fintype κ] {a : κ → ℂ} {p q : κ → V'}
    (h : IsQuadOf om X a p q) : IsQuadOf om' X' a (fun i => E.symm (p i)) (fun i => E.symm (q i)) := by
  intro l v
  have := h (l ∘ₗ (E.symm : V' →L[ℝ] V).toLinearMap) (E v)
  simp only [← hE, E.apply_symm_apply]
  rw [← hX] at this
  simpa using this
end GlobalTheory.Mem.Lift.OscBound
