-- Prove2me | solution 1 for GlobalTheory.GenMass.GlueLoc.mmfam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:19:39.880485+00:00
-- url     : https://prove2.me/submissions/f7bc960f-c640-4a1e-9016-10bb38839f25

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Definitions.hex_73.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedUnimodularLatticeIffLocalCompletions
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_3a.hex_08.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locFam_none
import Theorems.hex_24.hex_63.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locFam_some_inl
import Theorems.hex_fb.hex_3c.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locFam_some_inr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GenMass GlobalTheory.GenMass.GlueLoc
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
variable {D : D7} (Z : LocDat D)
variable (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) {T T' : D.host.E}
  (G : LFlag (VS D) D.R.rS T) (G' : LFlag (VS D) D.R.rS T')
namespace GlobalTheory.GenMass.GlueLoc
theorem _root_.solution (p : PlF D) (Λ : Submodule (Z.M p).L.O (Vp D p)) :
    (locH Z p).MMfam (tm FP G G' p Λ) = DualityBasisChange.locFam (locSp Z) Z.δ p G.fl G' := by
  funext b
  unfold Loc.HermSp.MMfam
  cases hs : (Z.M p).split with
  | none =>
    rw [DualityBasisChange.locFam_none (locSp Z) p G.fl G' hs]
    rcases b with a | a <;> rfl
  | some g =>
    rcases b with a | a
    · rw [DualityBasisChange.locFam_some_inl (locSp Z) p G.fl G' hs]; rfl
    · rw [DualityBasisChange.locFam_some_inr (locSp Z) p G.fl G' hs]; rfl
end GlobalTheory.GenMass.GlueLoc
