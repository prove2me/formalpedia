-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.LeafStep_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:05:23.584965+00:00
-- url     : https://prove2.me/submissions/d895c260-b699-44d9-b2d6-7b091dd14aed

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_f4.hex_36.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_BN_rs
import Theorems.hex_05.hex_3b.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_BN_ext
import Theorems.hex_00.hex_61.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_BN_loc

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
theorem _root_.solution (hSep : LeafSep) (hL : LeafSNloc) (hE : LeafSNext) : LateralTheory.CohomologicalPurity.Cl.Flq.LeafStep := by
  intro R _ K hZ hinj X U n hOK
  exact ⟨fun V W h a ha => BN_rs h a ha, fun W a H => BN_loc hZ hSep hL hOK W a H,
    fun V W h a ha => BN_ext hE hinj h a ha⟩
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
