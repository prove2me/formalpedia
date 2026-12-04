-- Prove2me | solution 1 for GlobalTheory.KeyGroup.lrep_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:52:38.408961+00:00
-- url     : https://prove2.me/submissions/61fded44-302d-42a5-a3fb-ebf292e34bac

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_52.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SymmMemOfMem
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubgroupUnitriangularPairsKeepingDoubleCos
import Theorems.hex_e6.hex_c8.Thm_GlobalTheory_KeyGroup_orth_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_f3.hex_84.Thm_PI_UnitaryGroupMassFormula_BetaModX_orth_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KeyGroup
variable {D : D7}
namespace GlobalTheory.KeyGroup
theorem _root_.solution {T1 T2 : D.host.E} {F1 : LFlag (VS D) D.R.rS T1} {G1 : LFlag (VS D) D.R.rS T2} {β : GV D}
    {Λ : LV D} (hi : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hΛ : ∀ x, β x ∈ Λ ↔ x ∈ Λ)
    (hX : ∀ x, β x ∈ Xsp G1 ↔ x ∈ Xsp F1) (x : (VS D).V) : β x ∈ Lrep Λ G1 ↔ x ∈ Lrep Λ F1 := by
  show (β x ∈ Λ ∧ β x ∈ orth (VS D) (Xsp G1)) ↔ (x ∈ Λ ∧ x ∈ orth (VS D) (Xsp F1))
  exact and_congr (hΛ x) (orth_iff hi hX x)
end GlobalTheory.KeyGroup
