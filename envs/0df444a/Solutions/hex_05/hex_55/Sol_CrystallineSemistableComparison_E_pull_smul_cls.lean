-- Prove2me | solution 1 for CrystallineSemistableComparison.E.pull_smul_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T20:40:19.937222+00:00
-- url     : https://prove2.me/submissions/fd871001-821e-43d5-87dd-d875b16a345d

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC
namespace CrystallineSemistableComparison.E
theorem _root_.solution {R' : Type} [CommRing R'] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
    {F : C ⥤ ModuleCat.{0} R'} (G : C' ⥤ C) (t : R') (y : CH.H F 2)
    (z : Cn (G ⋙ F) 2) (hz : d (G ⋙ F) 2 z = 0) (h : (Mor.restrict F G).pull 2 y = (cx (G ⋙ F)).cls z hz) :
    ∃ hz' : d (G ⋙ F) 2 (t • z) = 0, (cx (G ⋙ F)).cls (t • z) hz' = (Mor.restrict F G).pull 2 (t • y) := by
  refine ⟨by rw [map_smul, hz, smul_zero], ?_⟩
  exact ((((Mor.restrict F G).pull 2).map_smul t y).trans (congrArg (t • ·) h)).symm
end CrystallineSemistableComparison.E
