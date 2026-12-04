-- Prove2me | solution 1 for Formalism.L2.SG.EvalTPh.phLoc_int_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:20:40.553474+00:00
-- url     : https://prove2.me/submissions/bf56c9d4-3e52-4de9-aec0-09343a5510d4

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Mathlib
import Definitions.hex_f4.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTReg
import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_06.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CoefWeightedLocHolds
import Definitions.hex_7c.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_MeasurableMulGA
import Definitions.hex_ff.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTPh
import Theorems.hex_1a.hex_1c.Thm_Formalism_L2_SG_Closed_CoefWeightedLoc_holds
import Theorems.hex_97.hex_84.Thm_Formalism_L2_SG_Pf_WuDec_coefWeighted_of_gap
import Theorems.hex_1c.hex_50.Thm_Formalism_L2_SG_WuDecayPf_coef_integrable_of_weighted
import Theorems.hex_22.hex_c9.Thm_Formalism_L2_SG_WuDecayPf_continuous_coefV
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_af.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_IsPolyN_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.ProjRows Formalism.MainNotions.S
open scoped InnerProductSpace TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.EvalTPh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.EvalTPh
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D)
    (v : NumberField.InfinitePlace X.B.I.F) :
    Integrable (phLoc (ε := X.B.I.ε v) (X.B.σ v) (X.B.w v) (X.dv v)) (Formalism.REAL.muG (X.B.I.ε v)) := by
  have h := Formalism.L2.SG.WuDecayPf.coef_integrable_of_weighted X
    (Formalism.L2.SG.Pf.WuDec.coefWeighted_of_gap X Formalism.L2.SG.Closed.CoefWeightedLoc_holds hG) v
  have hs : Integrable (fun g => star (Formalism.L2.SG.WuDecayPf.coefV X v g)) (Formalism.REAL.muG (X.B.I.ε v)) :=
    Integrable.mono' h.norm
      ((Formalism.L2.SG.WuDecayPf.continuous_coefV X v).star).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by rw [norm_star])
  have h2 := hs.const_mul ((X.dv v : ℝ) : ℂ)
  convert h2 using 1
  funext g
  rfl
end Formalism.L2.SG.EvalTPh
