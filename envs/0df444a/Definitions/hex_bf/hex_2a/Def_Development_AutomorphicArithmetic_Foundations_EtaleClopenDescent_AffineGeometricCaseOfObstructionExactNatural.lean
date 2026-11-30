-- Prove2me | Definitions.hex_bf.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_AffineGeometricCaseOfObstructionExactNatural
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_AffineGeometricCaseOfObstructionExactNatural
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T23:26:26.312501+00:00
-- url     : https://prove2.me/theorems/bf2a4cd4-4b3b-5f31-84e1-61a1bff579db
-- title:
--   Affine Geometric Case Of Obstruction Exact Natural
-- statement:
--   Definitions and structural lemmas for Affine Geometric Case Of Obstruction Exact Natural, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/AffineGeometricCaseOfObstructionExactNatural.lean

import Mathlib
import Definitions.hex_7a.hex_1e.Def_Development_EtaleCohomology_EtaleSheaves_GeoProof
import Definitions.hex_c2.hex_40.Def_Development_EtaleCohomology_KummerTheory_FinSHen
import Definitions.hex_23.hex_32.Def_Development_EtaleCohomology_KummerTheory_FinCont
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_71.hex_ec.Thm_LateralTheory_KummerTheory_ExactPf_tr
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.E4 LateralTheory.E.Bridge_yfiPf LateralTheory.E.EtaleTopologySheaves LateralTheory.E.SecondDegreeKilling
namespace UpperTheory.Cb.MorphismCompositionLaws
section Maps
variable {Y B W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B)
abbrev mY {S S' : Scheme.{0}} {s : S ⟶ B} {s' : S' ⟶ B} (g : S' ⟶ S) (h : g ≫ s = s') :
    pullback p s' ⟶ pullback p s :=
  pullback.map p s' p s (𝟙 Y) g (𝟙 B) (by simp) (by simp [h])
abbrev mW {S S' : Scheme.{0}} {s : S ⟶ B} {s' : S' ⟶ B} (g : S' ⟶ S) (h : g ≫ s = s') :
    pullback (pullback.snd p s' ≫ s') ι ⟶ pullback (pullback.snd p s ≫ s) ι :=
  pullback.map _ _ _ _ (mY p g h) (𝟙 W) (𝟙 B)
    (by subst h; simp [pullback.lift_snd_assoc]) (by simp)
end Maps
section Transfer
def ContP (q : ℕ) (i n : ℤ) {J : Type} [Category J] (E : J → Spc) (L : Spc) (b : ∀ j, L ⟶ E j)
    (tr : ∀ {j k : J}, (j ⟶ k) → (E k ⟶ E j)) : Prop :=
  (∀ x : Ht q L n i, ∃ j, ∃ y : Ht q (E j) n i, pull (ZMod q) (b j) (tw q i) n y = x) ∧
  ∀ j (y : Ht q (E j) n i), pull (ZMod q) (b j) (tw q i) n y = 0 →
    ∃ (k : J) (f : j ⟶ k), pull (ZMod q) (tr f) (tw q i) n y = 0
end Transfer
section Isos
variable {Y B W C : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) (π : C ⟶ B)
def eY {S : Scheme.{0}} (g : S ⟶ C) (s : S ⟶ B) (h : g ≫ π = s) :
    pullback (pullback.snd p π) g ≅ pullback p s :=
  pullbackLeftPullbackSndIso p π g ≪≫ pullback.congrHom rfl h
@[reassoc (attr := simp)] theorem eY_hom_fst {S : Scheme.{0}} (g : S ⟶ C) (s : S ⟶ B) (h : g ≫ π = s) :
    (eY p π g s h).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ := by
  subst h; simp [eY]
@[reassoc (attr := simp)] theorem eY_hom_snd {S : Scheme.{0}} (g : S ⟶ C) (s : S ⟶ B) (h : g ≫ π = s) :
    (eY p π g s h).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  subst h; simp [eY]
end Isos
section IsosW
variable {Y B W C : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) (π : C ⟶ B)
theorem eY_inv_snd {S : Scheme.{0}} (g : S ⟶ C) (s : S ⟶ B) (h : g ≫ π = s) :
    (eY p π g s h).inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [Iso.inv_comp_eq, eY_hom_snd]
abbrev p2 : pullback (pullback.snd p π ≫ π) ι ⟶ C := pullback.fst _ _ ≫ pullback.snd p π
abbrev aW {S : Scheme.{0}} (g : S ⟶ C) : pullback (p2 p ι π) g ⟶ pullback (pullback.snd p π) g :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])
theorem equiv_hom_comp_projection {S : Scheme.{0}} (g : S ⟶ C) (s : S ⟶ B) (h : g ≫ π = s) :
    (aW p ι π g ≫ (eY p π g s h).hom) ≫ pullback.snd p s ≫ s =
      (pullback.fst (p2 p ι π) g ≫ pullback.snd (pullback.snd p π ≫ π) ι) ≫ ι := by
  subst h
  rw [Category.assoc, Category.assoc, eY_hom_snd_assoc]
  erw [pullback.lift_snd_assoc]
  rw [← pullback.condition (f := pullback.snd p π ≫ π) (g := ι),
    ← pullback.condition_assoc (f := p2 p ι π) (g := g)]
  simp only [Category.assoc]
theorem equiv_inv_comp_projection {S : Scheme.{0}} (g : S ⟶ C) (s : S ⟶ B) (h : g ≫ π = s) :
    ((pullback.fst (pullback.snd p s ≫ s) ι ≫ (eY p π g s h).inv) ≫ pullback.fst _ _) ≫ pullback.snd p π ≫ π =
      pullback.snd (pullback.snd p s ≫ s) ι ≫ ι := by
  simp only [Category.assoc]
  rw [pullback.condition_assoc, reassoc_of% (eY_inv_snd p π g s h), h]
  exact pullback.condition
def eW {S : Scheme.{0}} (g : S ⟶ C) (s : S ⟶ B) (h : g ≫ π = s) :
    pullback (p2 p ι π) g ≅ pullback (pullback.snd p s ≫ s) ι where
  hom := pullback.lift (aW p ι π g ≫ (eY p π g s h).hom) (pullback.fst _ _ ≫ pullback.snd _ _)
    (equiv_hom_comp_projection p ι π g s h)
  inv := pullback.lift
    (pullback.lift ((pullback.fst _ _ ≫ (eY p π g s h).inv) ≫ pullback.fst _ _) (pullback.snd _ _)
      (equiv_inv_comp_projection p ι π g s h))
    ((pullback.fst _ _ ≫ (eY p π g s h).inv) ≫ pullback.snd _ _)
    (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, Category.assoc, pullback.condition, Category.assoc])
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      · simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← Iso.eq_comp_inv, Category.id_comp]
      apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
end IsosW
section Nat
variable {Y B W C : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) (π : C ⟶ B)
variable {S S' : Scheme.{0}} {g : S ⟶ C} {g' : S' ⟶ C} {s : S ⟶ B} {s' : S' ⟶ B}
abbrev bc {X : Scheme.{0}} (P : X ⟶ C) (k : S' ⟶ S) (hg : k ≫ g = g') : pullback P g' ⟶ pullback P g :=
  pullback.map _ _ _ _ (𝟙 _) k (𝟙 _) (by simp) (by simp [hg])
end Nat
section Cont
variable {q : ℕ} [NeZero q] {R : CommRingCat.{0}} {J : Type} [SmallCategory J] [IsFiltered J]
  {D : J ⥤ CommRingCat.{0}} {c : Cocone D} (hc : IsColimit c) {u : ∀ j, R ⟶ D.obj j}
  (hu : ∀ {j k : J} (f : j ⟶ k), u j ≫ D.map f = u k) {v : R ⟶ c.pt} (hv : ∀ j, u j ≫ c.ι.app j = v)
end Cont
section Cont2
variable {q : ℕ} [NeZero q] {R : CommRingCat.{0}} {J : Type} [SmallCategory J] [IsFiltered J]
  {D : J ⥤ CommRingCat.{0}} {c : Cocone D} (hc : IsColimit c) {u : ∀ j, R ⟶ D.obj j}
  (hu : ∀ {j k : J} (f : j ⟶ k), u j ≫ D.map f = u k) {v : R ⟶ c.pt} (hv : ∀ j, u j ≫ c.ι.app j = v)
  {Y B W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) (π : Spec R ⟶ B)
  {s : ∀ j, Spec (D.obj j) ⟶ B} {sL : Spec c.pt ⟶ B}
  (hs : ∀ j, Spec.map (u j) ≫ π = s j) (hsL : Spec.map v ≫ π = sL)
  (h1 : ∀ j, Spec.map (c.ι.app j) ≫ s j = sL)
  (h2 : ∀ {j k : J} (f : j ⟶ k), Spec.map (D.map f) ≫ s j = s k)
end Cont2
section Main
end Main
end UpperTheory.Cb.MorphismCompositionLaws


