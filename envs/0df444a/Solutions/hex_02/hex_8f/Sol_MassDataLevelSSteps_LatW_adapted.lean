-- Prove2me | solution 1 for MassDataLevelSSteps.LatW.adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:24:17.623822+00:00
-- url     : https://prove2.me/submissions/5bbbc8d7-3cb1-40ad-838c-57c01fd08f53

import Mathlib
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_2a.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatAdapted
import Theorems.hex_a3.hex_54.Thm_MassDataLevelSSteps_LatW_crd_mem_span
import Theorems.hex_78.hex_38.Thm_MassDataLevelSSteps_LatW_latSpanS_le
import Theorems.hex_48.hex_d7.Thm_MassDataLevelSSteps_FrameW_hE_crdOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatW
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace MassDataLevelSSteps.LatW
theorem _root_.solution (w : D.what₂.Word) :
    Formalism.L2.SG.Volumes.Adapted X.B.I.F X.B.I.E X.B.I.cm.sig X.B.I.n X.B.I.J (frameOf X w) (LX X) (LW X) (LY X) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have h := crd_mem_span X (latSpanS_le _ _ hy)
    rw [← Set.range_comp] at h
    exact h
  · rintro _ ⟨y, hy, rfl⟩
    have h := crd_mem_span X (latSpanS_le _ _ hy)
    rw [← Set.range_comp] at h
    exact h
  · rintro _ ⟨y, hy, rfl⟩ a
    have h := X.Lb_perp y hy a
    constructor
    · show hE _ _ (crdOf X.B.I X.ιE X.bas (X.eX a)) (crdOf X.B.I X.ιE X.bas y) = 0
      rw [FrameW.hE_crdOf, h.1, map_zero]
    · show hE _ _ (crdOf X.B.I X.ιE X.bas (X.fY a)) (crdOf X.B.I X.ιE X.bas y) = 0
      rw [FrameW.hE_crdOf, h.2, map_zero]
end MassDataLevelSSteps.LatW
