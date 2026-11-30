-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscBound.detPlus_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:50:56.379154+00:00
-- url     : https://prove2.me/submissions/ae15cbb8-1a49-48d9-9e61-c9f820eb9a36

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound
import Theorems.hex_43.hex_b6.Thm_GlobalTheory_Mem_Lift_OscBound_crd_kM
import Theorems.hex_ee.hex_10.Thm_GlobalTheory_RealWeil_UnitaryOsc_crd_cplx
import Theorems.hex_ef.hex_9d.Thm_GlobalTheory_RealWeil_UnitaryOsc_norm_sq_crd
import Theorems.hex_af.hex_0b.Thm_GlobalTheory_T_gaussianPairing_unitaryGroup_two_three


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
theorem _root_.solution {s : Matrix ι ι ℂ} (hs1 : sᴴ = s) (hs2 : s * s = 1) {G : Type} [Group G] (m : G →* Matrix ι ι ℂ)
    (hms : ∀ g, (m g)ᴴ * s * m g = s) :
    (∀ g, star (dP s (m g)) * dP s (m g) * lam (kM m g) = 1) ∧
    ∀ g g', dP s (m g) * dP s (m g') * mu (cplx s hs1 hs2) (kM m (g * g')) (kM m g) =
      dP s (m (g * g')) * lam (kM m (g * g')) := by
  obtain ⟨hl, hmu⟩ := GlobalTheory.T.gaussianPairing_unitaryGroup_two_three (EuclideanSpace ℂ ι) ι (crd ι) norm_sq_crd s hs1 hs2 (cplx s hs1 hs2)
    (crd_cplx s hs1 hs2)
  have hk := crd_kM m
  refine ⟨fun g => ?_, fun g g' => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hl (m g) (kM m g) (hms g) (hk g)
    have : star (dP s (m g)) ≠ 0 := star_ne_zero.2 e1
    rw [e3, e2]
    field_simp
  · obtain ⟨e1, e2, e3⟩ := hl (m (g * g')) (kM m (g * g')) (hms _) (hk _)
    have e4 := (hl (m g) (kM m g) (hms g) (hk g)).1
    have e5 := (hl (m g') (kM m g') (hms g') (hk g')).1
    have : star (dP s (m (g * g'))) ≠ 0 := star_ne_zero.2 e1
    have e6 : (m g)⁻¹ * m (g * g') = m g' := by
      have : m g⁻¹ * m g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      rw [Matrix.inv_eq_left_inv this, ← map_mul, inv_mul_cancel_left]
    rw [hmu (m (g * g')) (m g) (kM m (g * g')) (kM m g) (hms _) (hms _) (hk _) (hk _), e3, e2, e6]
    field_simp
end GlobalTheory.Mem.Lift.OscBound
