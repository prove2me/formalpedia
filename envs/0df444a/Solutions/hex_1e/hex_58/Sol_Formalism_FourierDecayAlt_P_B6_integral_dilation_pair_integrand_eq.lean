-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B6.integral_dilation_pair_integrand_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T18:49:05.178872+00:00
-- url     : https://prove2.me/submissions/a44db0cc-50e3-4a55-85a2-66201de15003

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Theorems.hex_27.hex_04.Thm_Formalism_FourierDecayAlt_P_B6_dilation_action_measurable
import Theorems.hex_3a.hex_af.Thm_Formalism_FourierDecayAlt_P_B6_map_measure_dilation_pair_eq_smul
import Theorems.hex_3c.hex_99.Thm_Formalism_FourierDecayAlt_P_B6_aestronglyMeasurable_dilation_pair_integrand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
variable {D : RealPlaceData k r Wp Wq} {Ξ : Mat k r → NNReal} {α : ℝ}
namespace Formalism.FourierDecayAlt.P.B6
theorem _root_.solution (H : Hyp D Ξ α) (hJ : DilJac D) {F F' : Mat k r → (Wq →L[ℂ] Wp)} {c c' : ℝ}
    (hF : admitted α c F) (hF' : admitted α c' F') {w₁ w₂ : ℝ → ℝ} (h₁ : IsTest w₁) (h₂ : IsTest w₂) {t : ℝ × ℝ}
    (h1 : 0 < t.1) (h2 : 0 < t.2) :
    (∫ p, fourierWeightedPhase D F F' w₁ w₂ (dilation₂ t p) ∂D.μSS) =
      ((((t.1 * t.2) ^ kap k r)⁻¹ : ℝ) : ℂ) * ∫ p, fourierWeightedPhase D F F' w₁ w₂ p ∂D.μSS := by
  have hm := map_measure_dilation_pair_eq_smul hJ h1 h2
  have e : (∫ q, fourierWeightedPhase D F F' w₁ w₂ q ∂(D.μSS.map (dilation₂ t))) = ∫ p, fourierWeightedPhase D F F' w₁ w₂ (dilation₂ t p) ∂D.μSS :=
    integral_map (dilation_action_measurable t).aemeasurable
      (by rw [hm]; exact (aestronglyMeasurable_dilation_pair_integrand H hF hF' h₁ h₂).smul_measure _)
  rw [← e, hm, integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_pow, mul_inv]
end Formalism.FourierDecayAlt.P.B6
