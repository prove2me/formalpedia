-- Prove2me | Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:15.660256+00:00
-- url     : https://prove2.me/theorems/bfbf42ab-9a99-5f20-8f74-4ac898faf4b3
-- title:
--   Leaf Bd Cut
-- statement:
--   Definitions and structural lemmas for Leaf Bd Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafBdCut.lean

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity.Bd
section Defs
variable {R : Type} [CommRing R] {A B D : Cx R}
abbrev pb (f : A ⟶ B) {I : Cx R} {n : ℤ} (c : Cochain B I n) : Cochain A I n := (Cochain.ofHom f).comp c (zero_add n)
abbrev hpb (f : A ⟶ B) (I : Cx R) (n : ℤ) : CohomologyClass B I n →+ CohomologyClass A I n :=
  cpre (Cocycle.ofHom f) I n n (zero_add n)
structure Good (i : A ⟶ B) (l r : B ⟶ D) (I : Cx R) : Prop where
  w : i ≫ l = i ≫ r
  surj : ∀ (n : ℤ) (a : Cochain A I n), ∃ c : Cochain B I n, pb i c = a
  glue : ∀ (n : ℤ) (c c' : Cochain B I n), pb i c = pb i c' → ∃ b : Cochain D I n, pb l b = c ∧ pb r b = c'
  ext : ∀ (n : ℤ) (b b' : Cochain D I n), pb l b = pb l b' → pb r b = pb r b' → b = b'
def Tri (i : A ⟶ B) (l r : B ⟶ D) {I : Cx R} {n : ℤ} (a : Cocycle A I n) (c : Cochain B I n)
    (b : Cocycle D I (n + 1)) : Prop :=
  pb i c = a.1 ∧ pb l b.1 = δ n (n + 1) c ∧ pb r b.1 = 0
def IsDelta (i : A ⟶ B) (l r : B ⟶ D) (I : Cx R) (n : ℤ) (d : CohomologyClass A I n →+ (hpb r I (n + 1)).ker) : Prop :=
  ∀ (a : Cocycle A I n) (c : Cochain B I n) (b : Cocycle D I (n + 1)), Tri i l r a c b →
    (d (CohomologyClass.mk a)).1 = CohomologyClass.mk b
end Defs
def LeafMono : Prop := ∀ (R : Type) [CommRing R] {U E : Spc} (f : U ⟶ E), Mono f → ∀ p : ℤ, Mono (((chains R).map f).f p)
def LeafPush : Prop := ∀ (R : Type) [CommRing R] {U E E' D : Spc} (f : U ⟶ E) (g : U ⟶ E') (l : E ⟶ D) (r : E' ⟶ D),
  IsPushout f g l r → ∀ p : ℤ, IsPushout (((chains R).map f).f p) (((chains R).map g).f p) (((chains R).map l).f p)
    (((chains R).map r).f p)
def LeafGood : Prop := ∀ (R : Type) [CommRing R] {A B D : Cx R} (i : A ⟶ B) (l r : B ⟶ D) (I : Cx R),
  (∀ p, Mono (i.f p)) → (∀ p, IsPushout (i.f p) (i.f p) (l.f p) (r.f p)) → (∀ p, Injective (I.X p)) → Good i l r I
def LeafDelta : Prop := ∀ (R : Type) [CommRing R] {A B D : Cx R} (i : A ⟶ B) (l r : B ⟶ D) (I : Cx R),
  Good i l r I → ∀ n : ℤ, ∃ d, IsDelta i l r I n d
def LeafExact : Prop := ∀ (R : Type) [CommRing R] {A B D : Cx R} (i : A ⟶ B) (l r : B ⟶ D) (I : Cx R),
  Good i l r I → ∀ (n : ℤ) d, IsDelta i l r I n d →
    Function.Exact ((hpb l I n).comp (hpb r I n).ker.subtype) (hpb i I n) ∧ Function.Exact (hpb i I n) d ∧
    Function.Exact d ((hpb l I (n + 1)).comp (hpb r I (n + 1)).ker.subtype)
def LeafGen : Prop := ∀ (R : Type) [CommRing R] (P : PSh),
  (∀ {V U : Scheme.{0}} (g : V ⟶ U) (x : P.obj (op U)), Sec.res g (freeGen R P U x) = freeGen R P V (P.map g.op x)) ∧
  (∀ (P' : PSh) (f : P ⟶ P') (U : Scheme.{0}) (x : P.obj (op U)),
    Sec.map ((free R).map f) (freeGen R P U x) = freeGen R P' U (f.app (op U) x)) ∧
  (∀ (G : Shv R) (φ ψ : (free R).obj P ⟶ G),
    (∀ (U : Scheme.{0}) (x : P.obj (op U)), Sec.map φ (freeGen R P U x) = Sec.map ψ (freeGen R P U x)) → φ = ψ) ∧
  ∀ (G : Shv R) (t : ∀ U : Scheme.{0}, P.obj (op U) → Sec G U),
    (∀ {V U : Scheme.{0}} (g : V ⟶ U) (x : P.obj (op U)), Sec.res g (t U x) = t V (P.map g.op x)) →
    ∃ φ : (free R).obj P ⟶ G, ∀ (U : Scheme.{0}) (x : P.obj (op U)), Sec.map φ (freeGen R P U x) = t U x
def LeafImgHom : Prop := ∀ (S R : Type) [CommRing S] [CommRing R] (I : Cx S) (J : Cx R) (ρ : SemiMap I J),
  ∃ T : ∀ (P : PSh) (s : ℤ), ((free S).obj P ⟶ I.X s) →+ ((free R).obj P ⟶ J.X s),
    (∀ (P : PSh) (s : ℤ) (φ : (free S).obj P ⟶ I.X s) (U : Scheme.{0}) (x : P.obj (op U)),
      Sec.map (T P s φ) (freeGen R P U x) = ρ.app U s (Sec.map φ (freeGen S P U x))) ∧
    (∀ (P : PSh) (s t : ℤ) (φ : (free S).obj P ⟶ I.X s), T P t (φ ≫ I.d s t) = T P s φ ≫ J.d s t) ∧
    ∀ (P P' : PSh) (f : P ⟶ P') (s : ℤ) (φ : (free S).obj P' ⟶ I.X s),
      T P s ((free S).map f ≫ φ) = (free R).map f ≫ T P' s φ
def LeafImg : Prop := ∀ (S R : Type) [CommRing S] [CommRing R] (I : Cx S) (J : Cx R) (ρ : SemiMap I J),
  ∃ T : ∀ (E : Spc) (n : ℤ), Cochain ((chains S).obj E) I n →+ Cochain ((chains R).obj E) J n,
    (∀ (E : Spc) (n : ℤ) (α : Cochain ((chains S).obj E) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0})
      (x : Sx E p U), ev (T E n α) p s h U x = ρ.app U s (ev α p s h U x)) ∧
    (∀ (E : Spc) (n m : ℤ) (α : Cochain ((chains S).obj E) I n), T E m (δ n m α) = δ n m (T E n α)) ∧
    ∀ (E E' : Spc) (f : E ⟶ E') (n : ℤ) (α : Cochain ((chains S).obj E') I n),
      T E n (pb ((chains S).map f) α) = pb ((chains R).map f) (T E' n α)
end LateralTheory.CohomologicalPurity.Bd


