-- Prove2me | Definitions.hex_13.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopLocPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopLocPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:37:00.238927+00:00
-- url     : https://prove2.me/theorems/130c3576-3517-59ef-bfa4-216cdd93898f
-- title:
--   Loop Loc Pf
-- statement:
--   Definitions and structural lemmas for Loop Loc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LoopLocPf.lean

import Mathlib
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Definitions.hex_ca.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_IsLowUnitHBaseVector
import Definitions.hex_6f.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselOfWPf
import Definitions.hex_94.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBTheta
import Theorems.hex_e8.hex_38.Thm_Formalism_L2_SG_LocWSOf_deg_eq
import Theorems.hex_43.hex_44.Thm_Formalism_L2_SG_LocWSOf_goodS_of
import Theorems.hex_24.hex_0c.Thm_Formalism_L2_SG_LocWSOf_goodW_of
import Theorems.hex_d1.hex_03.Thm_Formalism_L2_SG_Pf_LocF_locFactor_holds
import Theorems.hex_ae.hex_be.Thm_Formalism_L2_SG_Pf_colsTypeTr
import Theorems.hex_6f.hex_b7.Thm_Formalism_L2_SG_Pf_dsTr
import Theorems.hex_86.hex_a3.Thm_Formalism_L2_SG_Pf_goodSRest_all
import Theorems.hex_e3.hex_94.Thm_Formalism_L2_SG_Pf_haarTr
import Theorems.hex_ba.hex_d2.Thm_Formalism_L2_SG_Pf_wuBesselOfLoc_all
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_9c.hex_a0.Thm_Formalism_MainNotions_BridgeCS3dBOW_besselOfW_of_jsz
import Theorems.hex_6a.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_deg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
namespace Formalism.L2.SG.Pf.LoopLoc
variable {D : D7}
variable [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow] [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] in

theorem wuBessel_of {X : HidaSetting D} {θ : ℝ} (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D)
    (hJ : PI.BesselMapUniq.BesselMapUniq) (C : Choice X θ) : WuBessel C :=
  Formalism.L2.SG.Pf.wuBesselOfLoc_all C hG (Formalism.MainNotions.BridgeCS3dBOW.besselOfW_of_jsz hJ)
    (Formalism.L2.SG.Pf.LocF.locFactor_holds hG C) (fun τ => Formalism.L2.SG.Pf.dsTr C τ) (fun τ => Formalism.L2.SG.Pf.haarTr C τ)
    (fun u τ => Formalism.L2.SG.Pf.colsTypeTr C u τ)
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow] in

def loopLocDatOf (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) (hT : Formalism.BasicNotions.dsigTie D)
    (hJ : PI.BesselMapUniq.BesselMapUniq) {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) {large₂ : SizeData₂ D} {C1 : ℝ}
    (hwin : normWin D large₂ C1 θ) (u u' : D.what₂.Word) : Formalism.L2.SG.LoopTieOf.LoopLocDat D large₂ u u' C1 where
  θ := θ
  θ_win := hwin
  W τ := locW C u u' τ
  goodW τ := goodW_of C u u' τ (Formalism.L2.SG.Pf.colsTypeTr C u τ) (Formalism.L2.SG.Pf.colsTypeTr C u' τ)
    (Formalism.L2.SG.Pf.zTr C u τ) (Formalism.L2.SG.Pf.zTr C u' τ) (Formalism.L2.SG.Pf.haarTr C τ)
  A τ := locS (wuBessel_of hG hJ C) u u' τ
  goodS τ := goodS_of (wuBessel_of hG hJ C) u u' τ (Formalism.L2.SG.Pf.goodSRest_all hG hT (wuBessel_of hG hJ C) u u' τ)
  deg_eq τ := deg_eq (wuBessel_of hG hJ C) u u' τ
end Formalism.L2.SG.Pf.LoopLoc


