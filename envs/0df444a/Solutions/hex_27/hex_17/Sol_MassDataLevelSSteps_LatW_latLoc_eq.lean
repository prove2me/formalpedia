-- Prove2me | solution 1 for MassDataLevelSSteps.LatW.latLoc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:06:46.161573+00:00
-- url     : https://prove2.me/submissions/e3ed7bca-4dd7-41db-9b9d-cfac6cb49377

import Mathlib
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_2a.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatAdapted
import Theorems.hex_f6.hex_be.Thm_MassDataLevelSSteps_LatW_crd_add
import Theorems.hex_ea.hex_a1.Thm_MassDataLevelSSteps_LatW_crd_mem_L
import Theorems.hex_ac.hex_40.Thm_MassDataLevelSSteps_LatW_L_crd
import Theorems.hex_98.hex_f8.Thm_MassDataLevelSSteps_LatW_ratV_add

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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 X.B.I.F)) :
    latLoc (E := X.B.I.E) v (LX X ∪ LW X ∪ LY X) = latLoc v (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := by
  apply le_antisymm
  · apply Submodule.span_mono
    apply Set.image_mono
    rintro _ ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact crd_mem_L X (by rw [X.Lam_split]; exact Submodule.mem_sup_left (Submodule.mem_sup_left hy))
    · exact crd_mem_L X (by rw [X.Lam_split]; exact Submodule.mem_sup_left (Submodule.mem_sup_right hy))
    · exact crd_mem_L X (by rw [X.Lam_split]; exact Submodule.mem_sup_right hy)
  · apply Submodule.span_le.2
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := L_crd X hx
    rw [X.Lam_split] at hy
    obtain ⟨ab, hab, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hab
    rw [crd_add, crd_add, ratV_add, ratV_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.subset_span ⟨crd X a, Or.inl (Or.inl ⟨a, ha, rfl⟩), rfl⟩
    · exact Submodule.subset_span ⟨crd X b, Or.inl (Or.inr ⟨b, hb, rfl⟩), rfl⟩
    · exact Submodule.subset_span ⟨crd X c, Or.inr ⟨c, hc, rfl⟩, rfl⟩
end MassDataLevelSSteps.LatW
