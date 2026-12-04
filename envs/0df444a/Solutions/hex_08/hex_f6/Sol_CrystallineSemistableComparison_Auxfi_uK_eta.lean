-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfi.uK_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:01:43.38289+00:00
-- url     : https://prove2.me/submissions/cfff6865-0808-4aa6-af6d-5ef6f6fd4ae8

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
import Definitions.hex_27.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDifferentialOneInclusion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfi
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R) {A : C} (P : Powers j A)
namespace CrystallineSemistableComparison.Auxfi
theorem _root_.solution (n : ℕ) (x : F.obj (P.K (n + 1))) :
    (elMor (uK j P n) (j ⋙ F)).hom.f 0 (eta j F P n x) = ptsAug j F (P.K (n + 1)) x := by
  funext s
  change (F.map (zz j P ((CategoryOfElements.map (uK j P n)).obj (s.obj (Fin.last 0))))).hom x =
    (F.map (show P.K (n + 1) ⟶ j.obj (s.obj (Fin.last 0)).1 from (s.obj (Fin.last 0)).2)).hom x
  congr 3
  symm
  refine zz_uniq j P ((CategoryOfElements.map (uK j P n)).obj (s.obj (Fin.last 0))) _ ?_ (fun i => rfl)
  change P.a (n + 1) ≫ _ = P.f ≫ P.ι (n + 1) 0 ≫ _
  rw [← Category.assoc, P.w]
end CrystallineSemistableComparison.Auxfi
