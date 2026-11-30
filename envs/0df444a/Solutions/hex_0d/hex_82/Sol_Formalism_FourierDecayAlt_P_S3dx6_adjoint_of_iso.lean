-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.S3dx6.adjoint_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:18:31.454888+00:00
-- url     : https://prove2.me/submissions/5002df36-9370-4c56-89b1-89f62a56b6e2

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
import Definitions.hex_2c.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointOfIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.S3dx6
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (hAB : A.comp B = 1) (hA : ∀ v, ‖A v‖ = ‖v‖) :
    ContinuousLinearMap.adjoint A = B := by
  let T : E →ₗᵢ[ℂ] E := { toLinearMap := (A : E →ₗ[ℂ] E), norm_map' := hA }
  refine ((ContinuousLinearMap.eq_adjoint_iff B A).mpr fun x y => ?_).symm
  have hx : A (B x) = x := by rw [← ContinuousLinearMap.comp_apply, hAB]; rfl
  calc ⟪B x, y⟫_ℂ = ⟪T (B x), T y⟫_ℂ := (T.inner_map_map _ _).symm
    _ = ⟪x, A y⟫_ℂ := by show ⟪A (B x), A y⟫_ℂ = _; rw [hx]
end Formalism.FourierDecayAlt.P.S3dx6
