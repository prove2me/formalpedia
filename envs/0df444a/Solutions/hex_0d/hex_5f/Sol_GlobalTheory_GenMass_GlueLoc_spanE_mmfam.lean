-- Prove2me | solution 1 for GlobalTheory.GenMass.GlueLoc.spanE_mmfam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:49:37.379458+00:00
-- url     : https://prove2.me/submissions/8cc8eb8e-3021-4789-bd50-e772e1144596

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Definitions.hex_73.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedUnimodularLatticeIffLocalCompletions
import Theorems.hex_55.hex_de.Thm_GlobalTheory_GenMass_GlueLoc_span_mmfam
import Theorems.hex_08.hex_52.Thm_GlobalTheory_GenMass_GlueLoc_mmof_latIn
import Theorems.hex_ab.hex_42.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanEp_spanE
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanEp_spanO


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
    Submodule.span (D.s.atP p).Ep (Set.range ((locH Z p).MMfam (tm FP G G' p Λ))) =
      Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (UPair D G.fl G' : Set (VS D).V)) := by
  rw [← BBTie.bt_spanEp_spanO Z p, span_mmfam, lattice₂, BBTie.bt_spanEp_spanO Z p, ← (mmof_latIn G G').2,
    BBTie.bt_spanEp_spanE]
end GlobalTheory.GenMass.GlueLoc
