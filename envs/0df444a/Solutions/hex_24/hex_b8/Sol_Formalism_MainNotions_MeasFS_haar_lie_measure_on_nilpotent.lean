-- Prove2me | solution 1 for Formalism.MainNotions.MeasFS.haar_lie_measure_on_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:11:56.674969+00:00
-- url     : https://prove2.me/submissions/aeba198d-54f1-46b2-82c4-585d1750b117

import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Definitions.hex_4d.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_LieNUpper
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_88.hex_13.Def_Formalism_PeriodIntegrals_BesselPeriodGGP
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_da.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_IsHaarOnUWsetOfIsHaarOnOfUnivEqOne
import Theorems.hex_36.hex_7e.Thm_Formalism_MainNotions_MeasFS_haarLie_finite_compact
import Theorems.hex_72.hex_aa.Thm_Formalism_MainNotions_MeasFS_haarLie_ne_zero
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_ae.hex_68.Thm_Formalism_FourierDecayAlt_P_haar_measure_unique_up_to_scalar
import Theorems.hex_d2.hex_5c.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_exists
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_b6.hex_08.Thm_PI_WUN_muN_conc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.MeasFS
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.MainNotions.MeasFS
theorem _root_.solution (hL : NLeft) (κ : ℝ≥0∞) (h0 : κ ≠ 0) (hκ : κ ≠ ⊤) :
    Formalism.FourierDecayAlt.B.IsHaarOn (Nset k r) (Formalism.MainNotions.S.haarLie (Nset k r) κ) := by
  have hconc : Formalism.MainNotions.S.haarLie (Nset k r) κ (Nset k r)ᶜ = 0 := PI.WUN.muN_conc κ
  have hleft := hL k r κ h0 hκ
  have hfin := haarLie_finite_compact (k := k) (r := r) κ hκ
  obtain ⟨μ0, hμ0⟩ := Formalism.FourierDecayAlt.P.unipotent_haar_exists k r
  obtain ⟨c, hc⟩ := Formalism.FourierDecayAlt.P.haar_measure_unique_up_to_scalar k r (Nset k r) μ0 _ (Formalism.FourierDecayAlt.P.unipotent_radical_closed k r) hμ0
    hconc hleft hfin
  refine ⟨hconc, hleft, fun a ha => ?_, hfin, haarLie_ne_zero κ h0⟩
  rw [hc, Measure.map_smul, hμ0.right a ha]
end Formalism.MainNotions.MeasFS
