-- Prove2me | solution 1 for Formalism.MainNotions.BeBesselW.bessel_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:25:50.865843+00:00
-- url     : https://prove2.me/submissions/da7374b8-f9ff-4df7-b08a-b767934c248d

import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
import Definitions.hex_b1.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_GrowthIntegrals_BeBessel
import Theorems.hex_36.hex_9a.Thm_PI_WBL_Cv_BeC_cont_on
import Theorems.hex_17.hex_d3.Thm_PI_WBL_Cv_BeC_equiv_on
import Theorems.hex_a3.hex_57.Thm_PI_WBL_Cv_BeC_int_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BeBesselW
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace Formalism.MainNotions.BeBesselW
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H)) {V : H → Prop}
    (hG : GrpF k r z) (hσ : SigU σ) (hπ : PiU z π) (hψ : PsiF k r z c) (hM : MeasF z π μW μN)
    (hD : DecayOn μW μN σ V) {v : H} (hv : V v) (ξ : Wp) :
    IsBesselMapSm z (psi k r z c) σ π (fun u => be z c π μW μN σ u v ξ) := by
  refine ⟨fun w hw w' hw' => ?_, fun a w hw => ?_, fun h hh m hm w hw => ?_,
    cont_on z c π μW μN σ hG hπ hM hD v hv ξ⟩
  · show be z c π μW μN σ (w + w') v ξ = be z c π μW μN σ w v ξ + be z c π μW μN σ w' v ξ
    have e : be z c π μW μN σ (w + w') v = be z c π μW μN σ w v + be z c π μW μN σ w' v := by
      unfold be
      rw [← integral_add (int_on z c π μW μN σ hG hπ hM hD w hw v hv)
        (int_on z c π μW μN σ hG hπ hM hD w' hw' v hv)]
      congr 1
      funext p
      unfold beF
      rw [map_add, inner_add_right, add_mul, add_smul]
    rw [e]
    rfl
  · show be z c π μW μN σ (a • w) v ξ = a • be z c π μW μN σ w v ξ
    have e : be z c π μW μN σ (a • w) v = a • be z c π μW μN σ w v := by
      unfold be
      rw [← integral_smul]
      congr 1
      funext p
      unfold beF
      rw [map_smul, inner_smul_right, mul_assoc, mul_smul]
    rw [e]
    rfl
  · show be z c π μW μN σ (σ (h * m) w) v ξ = psi k r z c m • π h (be z c π μW μN σ w v ξ)
    rw [equiv_on z c π μW μN σ hG hσ hπ hψ hM hD h hh m hm w hw v hv]
    rfl
end Formalism.MainNotions.BeBesselW
