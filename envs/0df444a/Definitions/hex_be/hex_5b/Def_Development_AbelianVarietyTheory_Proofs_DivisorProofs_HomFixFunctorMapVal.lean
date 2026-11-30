-- Prove2me | Definitions.hex_be.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixFunctorMapVal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixFunctorMapVal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:13.655843+00:00
-- url     : https://prove2.me/theorems/be5b6c2d-d8bd-40a0-85f8-77d202cf7f76
-- title:
--   Hom Fix Functor Map Val
-- statement:
--   Definitions and structural lemmas for Hom Fix Functor Map Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomFixFunctorMapVal.lean

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_18.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRepresentableOfCover
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory.EndLoc.HomFixGlue
variable {S : Scheme.{0}}
def cmp (X : Over S) {T T' : Scheme.{0}} (c : T' ⟶ T) (t : T ⟶ S) :
    pullback X.hom (c ≫ t) ⟶ pullback X.hom t :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c) (by rw [pullback.condition, Category.assoc])
@[reassoc (attr := simp)]
theorem cmp_fst (X : Over S) {T T' : Scheme.{0}} (c : T' ⟶ T) (t : T ⟶ S) :
    cmp X c t ≫ pullback.fst X.hom t = pullback.fst X.hom (c ≫ t) := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
theorem cmp_snd (X : Over S) {T T' : Scheme.{0}} (c : T' ⟶ T) (t : T ⟶ S) :
    cmp X c t ≫ pullback.snd X.hom t = pullback.snd X.hom (c ≫ t) ≫ c := pullback.lift_snd _ _ _
variable (A B : Over S) [GrpObj A] [GrpObj B]
def baseHom {T T' : Scheme.{0}} (c : T' ⟶ T) (t : T ⟶ S)
    (Φ : (Over.pullback t).obj A ⟶ (Over.pullback t).obj B) :
    (Over.pullback (c ≫ t)).obj A ⟶ (Over.pullback (c ≫ t)).obj B :=
  Over.homMk (pullback.lift (cmp A c t ≫ Φ.left ≫ pullback.fst B.hom t) (pullback.snd A.hom (c ≫ t)) (by
    have h1 : Φ.left ≫ pullback.snd B.hom t = pullback.snd A.hom t := Over.w Φ
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc Φ.left, h1, cmp_snd_assoc]))
    (pullback.lift_snd _ _ _)
@[reassoc (attr := simp)]
theorem baseHom_fst {T T' : Scheme.{0}} (c : T' ⟶ T) (t : T ⟶ S)
    (Φ : (Over.pullback t).obj A ⟶ (Over.pullback t).obj B) :
    (baseHom A B c t Φ).left ≫ pullback.fst B.hom (c ≫ t) = cmp A c t ≫ Φ.left ≫ pullback.fst B.hom t :=
  pullback.lift_fst _ _ _
abbrev Pair (T : Scheme.{0}) : Type := Σ t : T ⟶ S, (Over.pullback t).obj A ⟶ (Over.pullback t).obj B
theorem pair_ext {T : Scheme.{0}} {t₁ t₂ : T ⟶ S} (h : t₁ = t₂)
    (Φ₁ : (Over.pullback t₁).obj A ⟶ (Over.pullback t₁).obj B)
    (Φ₂ : (Over.pullback t₂).obj A ⟶ (Over.pullback t₂).obj B)
    (hΦ : Φ₁.left ≫ pullback.fst B.hom t₁ =
      pullback.map A.hom t₁ A.hom t₂ (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp [h]) ≫ Φ₂.left ≫ pullback.fst B.hom t₂) :
    (⟨t₁, Φ₁⟩ : Pair A B T) = ⟨t₂, Φ₂⟩ := by
  subst h
  have e : pullback.map A.hom t₁ A.hom t₁ (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) = 𝟙 _ := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.id_comp] at hΦ
  congr 1
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact hΦ
  · exact (Over.w Φ₁).trans (Over.w Φ₂).symm
abbrev basePair {T T' : Scheme.{0}} (c : T' ⟶ T) (p : Pair A B T) : Pair A B T' :=
  ⟨c ≫ p.1, baseHom A B c p.1 p.2⟩
theorem basePair_id {T : Scheme.{0}} (p : Pair A B T) : basePair A B (𝟙 T) p = p := by
  obtain ⟨t, Φ⟩ := p
  refine pair_ext A B (Category.id_comp t) _ _ ?_
  simp only [basePair, baseHom_fst]
  congr 1
theorem basePair_comp {T T' T'' : Scheme.{0}} (c : T' ⟶ T) (c' : T'' ⟶ T') (p : Pair A B T) :
    basePair A B (c' ≫ c) p = basePair A B c' (basePair A B c p) := by
  obtain ⟨t, Φ⟩ := p
  refine pair_ext A B (Category.assoc c' c t) _ _ ?_
  have e : pullback.map A.hom ((c' ≫ c) ≫ t) A.hom (c' ≫ c ≫ t) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
      cmp A c' (c ≫ t) ≫ cmp A c t = cmp A (c' ≫ c) t := by
    apply pullback.hom_ext
    · simp [pullback.map]
      exact pullback.lift_fst _ _ _
    · simp [pullback.map]
      exact pullback.lift_snd_assoc _ _ _ _
  simp only [basePair, baseHom_fst, baseHom_fst_assoc]
  rw [← e]
  simp only [Category.assoc]
variable (L : LB A.left) (M : LB B.left)
def Good {T : Scheme.{0}} (p : Pair A B T) : Prop :=
  IsMonHom p.2 ∧ LBIso (L.pull (pullback.fst A.hom p.1)) ((M.pull (pullback.fst B.hom p.1)).pull p.2.left)
def Good' {T : Scheme.{0}} (p : Pair A B T) : Prop :=
  ∀ (T' : Scheme.{0}) (c : T' ⟶ T), Good A B L M (basePair A B c p)
theorem good'_basePair {T T' : Scheme.{0}} (c : T' ⟶ T) {p : Pair A B T} (h : Good' A B L M p) :
    Good' A B L M (basePair A B c p) := fun T'' c' => by
  rw [← basePair_comp]; exact h T'' (c' ≫ c)
def homFixFunctor : Scheme.{0}ᵒᵖ ⥤ Type where
  obj T := {p : Pair A B T.unop // Good' A B L M p}
  map c := TypeCat.ofHom fun p => ⟨basePair A B c.unop p.1, good'_basePair A B L M c.unop p.2⟩
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Subtype.ext (basePair_id A B p.1)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Subtype.ext (basePair_comp A B f.unop g.unop p.1)
def homFixProj : homFixFunctor A B L M ⟶ yoneda.obj S where
  app T := TypeCat.ofHom fun p => p.1.1
end GlobalTheory.EndLoc.HomFixGlue
namespace GlobalTheory.EndLoc.HomFixGlue
end GlobalTheory.EndLoc.HomFixGlue


