-- Prove2me | solution 1 for Formalism.MainNotions.BeBesselW.beBessel_DD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:01:50.7443+00:00
-- url     : https://prove2.me/submissions/d713b237-815b-45d0-b114-cc4118e3a16f

import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
import Definitions.hex_b1.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_GrowthIntegrals_BeBessel
import Theorems.hex_7f.hex_45.Thm_Formalism_MainNotions_BeBesselW_bessel_on_FI
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_6d.hex_c5.Thm_Formalism_MainNotions_LeviCoordinates_discrete_series_continuousOn
import Theorems.hex_87.hex_ea.Thm_PI_WBL_Cv_BeC_decayOn_of_pt
import Theorems.hex_cb.hex_4e.Thm_PI_WBL_Cv_BeC_ptDec_DD
import Theorems.hex_fe.hex_47.Thm_PI_WBL_Cv_grpAll
import Theorems.hex_f3.hex_7e.Thm_PI_WBL_Cv_piAll
import Theorems.hex_aa.hex_20.Thm_PI_WBL_Cv_psiAll
import Theorems.hex_83.hex_4c.Thm_PI_WBL_Cv_sigAll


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
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {u : Fin k → ℝ}
    (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H)) (w0 : H) (a : ℝ)
    (hσ : IsDSHpk k r ε lam σ) (hz : inWb k r z) (hT : 0 < Tz k r z) (hπ : IsHCTypeW k r z u π)
    (hM : MeasF z π μW μN)
    (hgr : Integrable (fun p : Mt k r × Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2 : Mx k r) ^ (1 - a))
      (μW.prod μN))
    (ha : 1 ≤ a) (h0 : PtB σ a w0) :
    ∀ v ∈ Formalism.MainNotions.BridgeLemma₄.DDsp σ w0, ∀ ξ : Wp, IsBesselMapSm z (psi k r z c) σ π
      (fun u => (∫ p, Formalism.MainNotions.DoubleDerivativeSmoothness.FI z c π σ u v p ∂(μW.prod μN)) ξ) := by
  intro v hv ξ
  have hG := grpAll k r z
  have hS := sigAll k r ε lam H σ hσ
  have hP := piAll k r z u Wp π hz hT hπ
  have hψ := psiAll k r z c hz
  have hD : DecayOn μW μN σ (fun v => v ∈ Formalism.MainNotions.BridgeLemma₄.DDsp σ w0) :=
    decayOn_of_pt z π μW μN σ a hG hM (fun w => Formalism.MainNotions.LeviCoordinates.discrete_series_continuousOn hσ w) hgr (ptDec_DD hG hS ha h0)
  exact bessel_on_FI z c π μW μN σ hG hS hP hψ hM hD hv ξ
end Formalism.MainNotions.BeBesselW
