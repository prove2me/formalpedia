-- Prove2me | solution 1 for CrystallineSemistableComparison.B.chPhi_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:25.264723+00:00
-- url     : https://prove2.me/submissions/fc623041-57a6-49dd-8107-5fcb30e69d8d

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_93.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FRiCalc
import Definitions.hex_6e.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FChart
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
theorem _root_.solution {C : Type u} [Category.{v} C] {C₁ : Type u'} [Category.{v'} C₁] {A : Type} (P : C ⥤ ChI A)
    (S : ChI A) (ι : C₁ ⥤ C) (hO : Onto ι (fun T => S.1 ⊆ (P.obj T).1)) :
    (chPhi P S ι hO.mem).IsEquivalence := by
  have := hO.full
  have := hO.faithful
  have : (chPhi P S ι hO.mem).Full :=
    ⟨fun {X Y} f => ⟨ι.preimage f.right, StructuredArrow.hom_ext _ _ (ι.map_preimage f.right)⟩⟩
  have : (chPhi P S ι hO.mem).Faithful :=
    ⟨fun {X Y} f g h => ι.map_injective (congrArg (fun k => CommaMorphism.right k) h)⟩
  have : (chPhi P S ι hO.mem).EssSurj := ⟨fun X => by
    obtain ⟨T₁, ⟨e⟩⟩ := hO.ess X.right (leOfHom X.hom)
    exact ⟨T₁, ⟨StructuredArrow.isoMk e (Subsingleton.elim _ _)⟩⟩⟩
  exact {}
end CrystallineSemistableComparison.B
