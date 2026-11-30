-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.LeafSep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:47:04.115636+00:00
-- url     : https://prove2.me/submissions/0ea45311-960f-4d74-aa91-c4bd42ca8418

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_5c.hex_11.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_sep_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution : LeafSep := by
  intro R _ G X W s H
  choose V h hx hs using H
  apply sep_cover G (fun k : {x : X // x ∈ W} => (V k.1 k.2).toScheme) (fun k => X.homOfLE (h k.1 k.2))
  · intro y
    have hy : W.ι y ∈ W := by
      have : W.ι y ∈ Set.range W.ι := ⟨y, rfl⟩
      rwa [Scheme.Opens.range_ι] at this
    refine ⟨⟨W.ι y, hy⟩, ?_⟩
    have : y ∈ (X.homOfLE (h (W.ι y) hy)).opensRange := by
      rw [Scheme.opensRange_homOfLE]; exact hx _ hy
    exact this
  · intro k; exact hs k.1 k.2
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
