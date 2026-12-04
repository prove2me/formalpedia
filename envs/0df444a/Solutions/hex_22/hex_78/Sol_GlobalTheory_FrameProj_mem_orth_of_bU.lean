-- Prove2me | solution 1 for GlobalTheory.FrameProj.mem_orth_of_bU
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:14:22.601593+00:00
-- url     : https://prove2.me/submissions/d554ffdb-edb9-4101-a100-e33992d40cb0

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Theorems.hex_50.hex_38.Thm_GlobalTheory_FrameProj_exists_sum_bU
import Theorems.hex_52.hex_31.Thm_GlobalTheory_FrameProj_mem_orth_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameProj
variable {D : D7}
theorem solution (U : Submodule D.host.E (VS D).V) (y : (VS D).V)
    (h : ∀ i, (VS D).hT (bU U i) y = 0) : y ∈ orth (VS D) U := by
  rw [mem_orth_iff]
  intro u hu
  obtain ⟨c, rfl⟩ := exists_sum_bU U hu
  simp [map_sum, LinearMap.sum_apply, h]
