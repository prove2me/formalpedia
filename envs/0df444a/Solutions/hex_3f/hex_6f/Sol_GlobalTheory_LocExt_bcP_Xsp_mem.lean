-- Prove2me | solution 1 for GlobalTheory.LocExt.bcP_Xsp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:38:40.282158+00:00
-- url     : https://prove2.me/submissions/1982d72c-9d3b-415e-8a90-9448ec2575fd

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Theorems.hex_03.hex_93.Thm_GlobalTheory_LocExt_baseChange_mem_span
import Theorems.hex_cb.hex_f4.Thm_GlobalTheory_LocExt_baseChange_flagVector_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocExt
variable {D : D7}
namespace GlobalTheory.LocExt
theorem _root_.solution (Z : LocDat D) (p : PlF D) {T : D.host.E} (F : LFlag (VS D) D.R.rS T) {x : (VS D).V}
    (hx : x ∈ Xsp F) : baseChange₂ D p x ∈ (locH Z p).X (scaled Z p (frame F)) := by
  have h := baseChange_mem_span p (s := Set.range F.fl.e) hx
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  have := baseChange_flagVector_mem_span Z p F Set.univ b (Set.mem_univ b)
  rw [Set.image_univ] at this
  exact this
end GlobalTheory.LocExt
