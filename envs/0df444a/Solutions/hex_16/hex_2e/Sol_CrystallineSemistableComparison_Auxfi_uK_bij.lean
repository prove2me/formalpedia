-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfi.uK_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:01:40.044377+00:00
-- url     : https://prove2.me/submissions/99e7ea3c-5a98-4590-867b-b821f507ef09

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
theorem _root_.solution (n : ℕ) (t : T) : Function.Bijective ((uK j P n).app t) := by
  constructor
  · intro z z' h
    have h' : ∀ i, P.ι (n + 1) i ≫ z = P.ι (n + 1) i ≫ z' := fun i => congrFun (congrArg Subtype.val h) i
    have hx : ∀ i, P.f ≫ P.ι (n + 1) i ≫ z' = P.a (n + 1) ≫ z' := fun i => by rw [← Category.assoc, P.w]
    exact (P.univ (n + 1) t (P.a (n + 1) ≫ z') (fun i => P.ι (n + 1) i ≫ z') hx).unique
      ⟨by rw [← P.w (n + 1) 0, Category.assoc, h' 0, ← Category.assoc], h'⟩ ⟨rfl, fun _ => rfl⟩
  · intro y
    refine ⟨zz j P ((cech (pmap j P) n).elementsMk t y), Subtype.ext (funext fun i => ?_)⟩
    exact (zz_spec j P ((cech (pmap j P) n).elementsMk t y)).2 i
end CrystallineSemistableComparison.Auxfi
