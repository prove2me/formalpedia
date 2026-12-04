-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.rep_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:46:07.455147+00:00
-- url     : https://prove2.me/submissions/d6a43885-7083-42b4-be06-a8e31b2bd34c

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Theorems.hex_4c.hex_61.Thm_CrystallineSemistableComparison_P_cup_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution {a b a' b' a'' b'' : IdF A} (h : MulOk a b a' b' a'' b'') {p q n : ℕ} (e : p + q = n)
    (z : CH.Cn (CH.modF A) p) (z' : CH.Cn (CH.modF A) q) (hz : ∀ s, z s ∈ a.S _) (hz' : ∀ s, z' s ∈ a'.S _)
    {c : CH.H (sq a b) p} {c' : CH.H (sq a' b') q} (hc : Rep a b z c) (hc' : Rep a' b' z' c') :
    (∀ s, (CH.mulP A).cupC e z z' s ∈ a''.S _) ∧ Rep a'' b'' ((CH.mulP A).cupC e z z') (h.pair.cup e c c') := by
  obtain ⟨f, hf, rfl, hv⟩ := hc
  obtain ⟨f', hf', rfl, hv'⟩ := hc'
  have ef : f = fun s => sqMk a b (z s) (hz s) := funext fun s => Subtype.ext (hv s)
  have ef' : f' = fun s => sqMk a' b' (z' s) (hz' s) := funext fun s => Subtype.ext (hv' s)
  subst ef ef'
  obtain ⟨hc, ec⟩ := CrystallineSemistableComparison.P.cup_cls h.pair e _ _ hf hf'
  refine ⟨fun s => h.aa _ (a.map_mem _ (hz ((CH.front_mono e).functor ⋙ s))) (a'.map_mem _ (hz' ((CH.back_mono e).functor ⋙ s))), _, hc, ec, fun s => ?_⟩
  exact congrArg Subtype.val (h.mul_mk _ _ (a.map_mem _ (hz ((CH.front_mono e).functor ⋙ s))) (a'.map_mem _ (hz' ((CH.back_mono e).functor ⋙ s))))
end CrystallineSemistableComparison.HT
