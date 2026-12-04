-- Prove2me | solution 1 for GlobalTheory.FamRep.isGrpPullback_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:52.432591+00:00
-- url     : https://prove2.me/submissions/478fdebc-d159-4acf-ba08-68cf03551753

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SurjectiveAppTopPullbackSndOfApp
import Definitions.hex_03.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppTopSurjective
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_71.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfLoc
import Theorems.hex_ea.hex_7a.Thm_GlobalTheory_FamRep_hom_ext_loc
import Theorems.hex_58.hex_92.Thm_GlobalTheory_FamRep_range_of_isPullback
import Theorems.hex_3f.hex_ff.Thm_GlobalTheory_FamRep_mul_left_pre
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamRep
namespace GlobalTheory.FamRep
theorem _root_.solution {S : Scheme.{0}} {A A' : Over S} [GrpObj A] [GrpObj A'] (φ : A.left ⟶ A'.left) [IsIso φ]
    (w : φ ≫ A'.hom = A.hom)
    (h : ∀ p : S, ∃ (W : Scheme.{0}) (x : W ⟶ S) (B : Over W) (_ : GrpObj B) (a : B.left ⟶ A.left),
      IsOpenImmersion x ∧ p ∈ Set.range x ∧ IsGrpPullback B A x a ∧ IsGrpPullback B A' x (a ≫ φ)) :
    IsGrpPullback A A' (𝟙 S) φ := by
  refine ⟨IsPullback.of_horiz_isIso ⟨by rw [w, Category.comp_id]⟩, fun T y z y₀ z₀ hy hz => ?_⟩
  refine hom_ext_loc fun q => ?_
  obtain ⟨W, x, B, _, a, hx, hp, ha, hb⟩ := h (T.hom q)
  let k := pullback.fst T.hom x
  let T' : Over W := Over.mk (pullback.snd T.hom x)
  have hk : k ≫ T.hom = T'.hom ≫ x := pullback.condition
  let y' : T' ⟶ B := Over.homMk (ha.1.lift (k ≫ y.left) T'.hom (by rw [Category.assoc, Over.w y, hk]))
    (ha.1.lift_snd _ _ _)
  let z' : T' ⟶ B := Over.homMk (ha.1.lift (k ≫ z.left) T'.hom (by rw [Category.assoc, Over.w z, hk]))
    (ha.1.lift_snd _ _ _)
  have ey : y'.left ≫ a = k ≫ y.left := ha.1.lift_fst _ _ _
  have ez : z'.left ≫ a = k ≫ z.left := ha.1.lift_fst _ _ _
  have e1 := ha.2 T' y' z' (pushPt ha.1.w y') (pushPt ha.1.w z') rfl rfl
  have e2 := hb.2 T' y' z' (pushPt hb.1.w y') (pushPt hb.1.w z') rfl rfl
  have e3 := mul_left_pre (T' := Over.mk (T'.hom ≫ x)) k hk y z (pushPt ha.1.w y') (pushPt ha.1.w z') ey ez
  have e4 := mul_left_pre (T := Over.mk (T.hom ≫ 𝟙 S)) (T' := Over.mk (T'.hom ≫ x)) k
    (by show k ≫ T.hom ≫ 𝟙 S = T'.hom ≫ x; rw [Category.comp_id, hk]) y₀ z₀ (pushPt hb.1.w y') (pushPt hb.1.w z')
    (by show y'.left ≫ a ≫ φ = _; rw [← Category.assoc, ey, hy, Category.assoc])
    (by show z'.left ≫ a ≫ φ = _; rw [← Category.assoc, ez, hz, Category.assoc])
  refine ⟨_, k, inferInstance, (range_of_isPullback (IsPullback.of_hasPullback T.hom x) q).2 hp, ?_⟩
  refine e4.symm.trans (e2.trans ?_)
  rw [← Category.assoc, ← e1, e3, Category.assoc]
end GlobalTheory.FamRep
