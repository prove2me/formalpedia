-- Prove2me | solution 1 for Formalism.MainStatements.RowRest.goodW_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:25:36.393681+00:00
-- url     : https://prove2.me/submissions/a76cf756-c046-444e-b731-ab86dda3b931

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_4b.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBChainG
import Definitions.hex_27.hex_90.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_StepThmBPinnedCOfN
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_24.hex_0c.Thm_Formalism_L2_SG_LocWSOf_goodW_of
import Theorems.hex_ae.hex_be.Thm_Formalism_L2_SG_Pf_colsTypeTr
import Theorems.hex_e3.hex_94.Thm_Formalism_L2_SG_Pf_haarTr
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.BDat Formalism.L2.SG.ThmBUseR
  Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BDatR Formalism.L2.SG.Pf.GoodS Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainStatements.RowRest
theorem _root_.solution {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) (u u' : D.what₂.Word) (τ : D.what₂.Tau) :
    GoodW D τ u u' θ (WX C u u' τ) :=
  goodW_of C u u' τ (colsTypeTr C u τ) (colsTypeTr C u' τ) (zTr C u τ) (zTr C u' τ) (haarTr C τ)
end Formalism.MainStatements.RowRest
