-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfSys.primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:08.879551+00:00
-- url     : https://prove2.me/submissions/1f41c903-ae90-4f47-988e-5ffaf706d290

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_e2.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechTripleRestrictCompositeInjectiveCohomologyFo
import Theorems.hex_a5.hex_9c.Thm_GlobalTheory_CompanionTheory_HopfSys_primitive_structure_sheaf_cohomology_class
import Theorems.hex_b9.hex_c2.Thm_GlobalTheory_CompanionTheory_HopfSys_liftAlong_pull1
import Theorems.hex_cd.hex_53.Thm_GlobalTheory_CompanionTheory_HopfSys_pMap_pull1
import Theorems.hex_9e.hex_17.Thm_GlobalTheory_CompanionTheory_HopfSys_qMap_pull1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge Limits
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfSys
variable {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A] {P : Type} [SemilatticeInf P] (S : Sys A.left P)
  [IsSeparated A.hom]
namespace GlobalTheory.CompanionTheory.HopfSys
theorem _root_.solution
    (hAx : ∀ c : HO1 (A ⊗ A).hom, IsPullO (wOver (lift (𝟙 A) (1 : A ⟶ A))) c 0 →
      IsPullO (wOver (lift (1 : A ⟶ A) (𝟙 A))) c 0 → c = 0)
    (hs : Function.Surjective (resSys A.hom S).pull1) (c : H1 (OSys A.hom S)) :
    (mMap A S).pull1 c = (pj A S).coef.pull1 ((boxL (OSys A.hom S)).pull1 c + (boxR (OSys A.hom S)).pull1 c) := by
  obtain ⟨c, rfl⟩ := hs c
  rw [map_add, ← pMap_pull1, ← qMap_pull1]
  have hm : (mMap A S).pull1 ((resSys A.hom S).pull1 c) = _ := liftAlong_pull1 (wOver μ[A]) S.fn _ (wFn A S) _ c
  have hp : (pMap A S).pull1 ((resSys A.hom S).pull1 c) = _ := liftAlong_pull1 (wOver (fst A A)) S.fn _ (wFn A S) _ c
  have hq : (qMap A S).pull1 ((resSys A.hom S).pull1 c) = _ := liftAlong_pull1 (wOver (snd A A)) S.fn _ (wFn A S) _ c
  rw [hm, hp, hq, ← map_add, primitive_structure_sheaf_cohomology_class A hAx]
end GlobalTheory.CompanionTheory.HopfSys
