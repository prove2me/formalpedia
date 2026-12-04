-- Prove2me | Definitions.hex_6e.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FChart
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FChart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T17:03:31.13815+00:00
-- url     : https://prove2.me/theorems/6e132a7f-b900-5635-87a6-67b21ce07423
-- title:
--   FChart
-- statement:
--   Definitions and structural lemmas for FChart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FChart.lean

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_93.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FRiCalc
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
namespace CrystallineSemistableComparison.B
abbrev ChI (A : Type) : Type := {S : Set A // S.Nonempty}
def chPi {C : Type u} [Category.{v} C] {A : Type} (Q : A → C → Prop)
    (hQ : ∀ α ⦃T T' : C⦄, (T ⟶ T') → Q α T → Q α T') (hA : ∀ T, ∃ α, Q α T) : C ⥤ ChI A where
  obj T := ⟨{α | Q α T}, hA T⟩
  map f := homOfLE (show _ ≤ _ from fun α h => hQ α f h)
def chPhi {C : Type u} [Category.{v} C] {C₁ : Type u'} [Category.{v'} C₁] {A : Type} (P : C ⥤ ChI A)
    (S : ChI A) (ι : C₁ ⥤ C) (hm : ∀ T, S.1 ⊆ (P.obj (ι.obj T)).1) : C₁ ⥤ StructuredArrow S P :=
  Functor.toStructuredArrow ι S P (fun T => homOfLE (show S ≤ _ from hm T)) (fun _ => Subsingleton.elim _ _)
end CrystallineSemistableComparison.B


