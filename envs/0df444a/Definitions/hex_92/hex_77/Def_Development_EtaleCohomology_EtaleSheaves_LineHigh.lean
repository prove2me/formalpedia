-- Prove2me | Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- name    : Development_EtaleCohomology_EtaleSheaves_LineHigh
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:38:13.907193+00:00
-- url     : https://prove2.me/theorems/9277262a-a330-5ec0-aaef-00bf43272c64
-- title:
--   Line High
-- statement:
--   Definitions and structural lemmas for Line High, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
namespace LateralTheory.E.t_E2Cut
structure Hyp : Prop where
  a1 : A1
  a2 : A2
  a3 : A3
  a4 : A4
  a5 : A5
  a7 : A7
  a8 : A8
  a9 : A9
  a10 : A10
  b1 : B1
  b2 : B2
  b3 : B3
  b4 : B4
  b5 : B5
  e1 : E1
abbrev cpt (A : Type) [CommRing A] [IsLocalRing A] :
    Spec (CommRingCat.of (IsLocalRing.ResidueField A)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
def PB (q : ℕ) (i : ℤ) {A : Type} [CommRing A] [IsLocalRing A] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) : Prop :=
  Eqv _ (sch.map (pullback.fst p (cpt A))) (tw q i)
def AICSch (Z : Scheme.{0}) : Prop := IsIntegral Z ∧ ∀ U : Z.Opens, IsAffineOpen U → (U : Set Z).Nonempty → AIC Γ(Z, U)
attribute [local instance] MvPolynomial.gradedAlgebra in

def P1 : Scheme.{0} := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)
def IsLine {L S : Scheme.{0}} (l : L ⟶ S) : Prop :=
  IsProper l ∧ ∃ f : L ⟶ P1, IsPullback f l (terminal.from P1) (terminal.from S)
def IL {Z S : Scheme.{0}} (c : Z ⟶ S) : Prop := ∃ (L : Scheme.{0}) (u : Z ⟶ L) (l : L ⟶ S), IsIntegralHom u ∧ IsLine l ∧ u ≫ l = c
inductive IT {S : Scheme.{0}} : ∀ {X : Scheme.{0}}, (X ⟶ S) → Prop
  | int {X : Scheme.{0}} (p : X ⟶ S) : IsIntegralHom p → IT p
  | step {Z T : Scheme.{0}} (c : Z ⟶ T) (k : T ⟶ S) (p : Z ⟶ S) : IT k → IL c → c ≫ k = p → IT p
def MV : Prop := Hyp → ∀ (R : Type) [CommRing R] (F : Shv R),
  ∃ δ : ∀ {U V X : Scheme.{0}} (f : U ⟶ X) (g : V ⟶ X) (n : ℤ), H R (sch.obj (pullback f g)) F n →+ H R (sch.obj X) F (n + 1),
    (∀ {U V X : Scheme.{0}} (f : U ⟶ X) (g : V ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g],
      Set.range f ∪ Set.range g = Set.univ → ∀ n : ℤ,
      (∀ (a : H R (sch.obj U) F n) (b : H R (sch.obj V) F n),
        pull R (sch.map (pullback.fst f g)) F n a = pull R (sch.map (pullback.snd f g)) F n b →
        ∃ x, pull R (sch.map f) F n x = a ∧ pull R (sch.map g) F n x = b) ∧
      (∀ w, δ f g n w = 0 ↔ ∃ a b, w = pull R (sch.map (pullback.fst f g)) F n a - pull R (sch.map (pullback.snd f g)) F n b) ∧
      ∀ x, (pull R (sch.map f) F (n + 1) x = 0 ∧ pull R (sch.map g) F (n + 1) x = 0) ↔ ∃ w, δ f g n w = x) ∧
    ∀ {U V X U' V' X' : Scheme.{0}} (f : U ⟶ X) (g : V ⟶ X) (f' : U' ⟶ X') (g' : V' ⟶ X') [IsOpenImmersion f] [IsOpenImmersion g]
      [IsOpenImmersion f'] [IsOpenImmersion g'], Set.range f ∪ Set.range g = Set.univ → Set.range f' ∪ Set.range g' = Set.univ →
      ∀ (u : U ⟶ U') (v : V ⟶ V') (p : X ⟶ X') (hu : f ≫ p = u ≫ f') (hv : g ≫ p = v ≫ g') (n : ℤ) w,
        δ f g n (pull R (sch.map (pullback.map f g f' g' u v p hu hv)) F n w) = pull R (sch.map p) F (n + 1) (δ f' g' n w)
def Cont : Prop := Hyp → ∀ (q : ℕ) {J : Type} [SmallCategory J] [IsCofiltered J] (D : J ⥤ Scheme.{0}) (c : Cone D), IsLimit c →
  (∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)) → (∀ j, CompactSpace (D.obj j)) → (∀ j, QuasiSeparatedSpace (D.obj j)) →
  (∀ j, IsUnit (q : Γ(D.obj j, ⊤))) → ∀ n i : ℤ,
  (∀ x : Ht q (sch.obj c.pt) n i, ∃ j y, pull _ (sch.map (c.π.app j)) _ _ y = x) ∧
  ∀ j (y : Ht q (sch.obj (D.obj j)) n i), pull _ (sch.map (c.π.app j)) _ _ y = 0 →
    ∃ (k : J) (f : k ⟶ j), pull _ (sch.map (D.map f)) _ _ y = 0
def ZLG : Prop := Hyp → ∀ (q : ℕ) {Y X S : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S]
  [QuasiCompact p] [QuasiSeparated p] [QuasiCompact f] [QuasiSeparated f], IsUnit (q : Γ(S, ⊤)) → ∀ i : ℤ,
  (∀ s : S, Eqv _ (sch.map (pullback.map (f ≫ p) (S.fromSpecStalk s) p (S.fromSpecStalk s) f (𝟙 _) (𝟙 _) (by simp) (by simp))) (tw q i)) →
  Eqv _ (sch.map f) (tw q i)
def HZero : Prop := Hyp → ∀ (q : ℕ) {Y X : Scheme.{0}} (f : Y ⟶ X), AICSch X → ConnectedSpace Y → IsUnit (q : Γ(X, ⊤)) → ∀ i : ℤ,
  Function.Bijective (pull _ (sch.map f) (tw q i) 0)
def AICAcyc : Prop := Hyp → ∀ (q : ℕ) (Z : Scheme.{0}) [CompactSpace Z] [QuasiSeparatedSpace Z], AICSch Z → IsUnit (q : Γ(Z, ⊤)) →
  Acyc q (sch.obj Z)
def QuotAcyc : Prop := Hyp → ∀ (q : ℕ) (B : Type) [CommRing B] [IsDomain B] (I : Ideal B), AIC B → IsUnit (q : B) → Acyc q (sp (B ⧸ I))
def IntPB : Prop := Hyp → ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A], SH A → IsUnit (q : A) → ∀ {X : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of A)), IsIntegralHom p → PB q i p
def Desc : Prop := Hyp → ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A], IsUnit (q : A) → ∀ {P : Scheme.{0}}
  (p : P ⟶ Spec (CommRingCat.of A)),
  (∀ (X : Scheme.{0}) (h : X ⟶ P), IsIntegralHom h → ∃ (Y : Scheme.{0}) (k : Y ⟶ X), IsIntegralHom k ∧ Surjective k ∧ PB q i (k ≫ h ≫ p)) →
  PB q i p
def Cover : Prop := Hyp → ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A], IsUnit (q : A) → ∀ {P : Scheme.{0}}
  [CompactSpace P] [QuasiSeparatedSpace P] (p : P ⟶ Spec (CommRingCat.of A)),
  (∀ (Z : Scheme.{0}) (h : Z ⟶ P), IsIntegralHom h → AICSch Z → PB q i (h ≫ p)) →
  ∃ (Y : Scheme.{0}) (k : Y ⟶ P), IsIntegralHom k ∧ Surjective k ∧ PB q i (k ≫ p)
def Stein : Prop := ∀ {Z S : Scheme.{0}} (g : Z ⟶ S) [QuasiCompact g] [QuasiSeparated g], AICSch Z →
  ∃ (T : Scheme.{0}) (c : Z ⟶ T) (k : T ⟶ S), AICSch T ∧ IsDominant c ∧ IsIntegralHom k ∧ c ≫ k = g
def Fib : Prop := Hyp → ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A], IsUnit (q : A) → ∀ {Z S : Scheme.{0}}
  (c : Z ⟶ S) (p : S ⟶ Spec (CommRingCat.of A)) [QuasiCompact p] [QuasiSeparated p] [QuasiCompact c] [QuasiSeparated c] [IsDominant c],
  AICSch Z → AICSch S →
  (∀ (B : Type) [CommRing B] [IsLocalRing B], SH B → IsUnit (q : B) → ∀ t : Spec (CommRingCat.of B) ⟶ S, PB q i (pullback.snd c t)) →
  (PB q i (c ≫ p) ↔ PB q i p)
def Chow : Prop := ∀ (A : Type) [CommRing A] {Z X : Scheme.{0}} (h : Z ⟶ X) (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p],
  IsIntegralHom h → AICSch Z → ∃ (Z' : Scheme.{0}) (c : Z' ⟶ Z), AICSch Z' ∧ IsDominant c ∧ IT c ∧ IT (c ≫ h ≫ p)
def LineZero : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A], SH A → ∀ {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)),
  IL p → AICSch Z → ConnectedSpace ↑(pullback p (cpt A))
def LineOne : Prop := Hyp → ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A], SH A → IsUnit (q : A) → ∀ {Z : Scheme.{0}}
  (p : Z ⟶ Spec (CommRingCat.of A)), IL p → AICSch Z → Subsingleton (Ht q (sch.obj (pullback p (cpt A))) 1 i)
def LineHigh : Prop := Hyp → ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A], IsUnit (q : A) → ∀ {Z : Scheme.{0}}
  (p : Z ⟶ Spec (CommRingCat.of A)), IL p → AICSch Z → ∀ n : ℤ, 2 ≤ n → Subsingleton (Ht q (sch.obj (pullback p (cpt A))) n i)
end LateralTheory.E.t_E2Cut
end


