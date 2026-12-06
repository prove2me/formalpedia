-- Prove2me | solution 2 for GlobalTheory.Unfold.RatCls.inv_mem_isometriesFixingBothFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:29:04.797028+00:00
-- url     : https://prove2.me/submissions/bb678144-71bb-4e85-bc92-9125d549e292

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalInnerDatumEqIffLocalDataEqStatement
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalAutomorphismLocalExtensionMovesLatticesStatement
import Definitions.hex_ae.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsComplementUnitaryMulActionLocalInnerDatumStatement
import Definitions.hex_f9.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalClassLatticesIffRationalClassLocalFrameP
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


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
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.RatCls
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T T' : D.host.E} {F : LFlag (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
namespace GlobalTheory.Unfold.RatCls
theorem _root_.solution {h : GV D} (hh : h ∈ H0 F F') : h⁻¹ ∈ H0 F F' := by
  refine ⟨Subgroup.inv_mem _ hh.1, fun a => ?_, fun a => ?_⟩
  · show h.symm (frame F a) = frame F a
    rw [LinearEquiv.symm_apply_eq, hh.2.1 a]
  · show h.symm (frame F' a) = frame F' a
    rw [LinearEquiv.symm_apply_eq, hh.2.2 a]
end GlobalTheory.Unfold.RatCls
