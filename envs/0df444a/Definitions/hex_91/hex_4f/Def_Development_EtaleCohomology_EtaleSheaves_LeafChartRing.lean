-- Prove2me | Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafChartRing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:23:17.943396+00:00
-- url     : https://prove2.me/theorems/914f98df-7f1a-5fbb-b118-580379f7be7d
-- title:
--   Leaf Chart Ring
-- statement:
--   Definitions and structural lemmas for Leaf Chart Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartRing.lean

import Definitions.hex_7d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterESix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
namespace LateralTheory.E.t_E6Cut
def ConnK (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {K L : Cx R} (f : K ⟶ L) : Prop :=
  ∀ n : ℤ, (n < c - 1 → Function.Bijective (HK.pull R f F n)) ∧ (n < c → Function.Injective (HK.pull R f F n))
def Conn (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {E E' : Spc} (f : E ⟶ E') : Prop := ConnK R F c ((chains R).map f)
def EtLoc (T : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ T) → Prop) : Prop :=
  ∃ S ∈ Scheme.etaleTopology.{0} T, ∀ (V : Scheme.{0}) (k : V ⟶ T), S k → P V k
def sxMap {E E' : Spc} (f : E ⟶ E') {p : ℕ} {T : Scheme.{0}} (x : Sx E p T) : Sx E' p T :=
  (f.app (op (SimplexCategory.mk p))).app (op T) x
def sxRes {E : Spc} {p : ℕ} {V T : Scheme.{0}} (k : V ⟶ T) (x : Sx E p T) : Sx E p V :=
  (E.obj (op (SimplexCategory.mk p))).map k.op x
def QIso {B W : Type} [CommRing B] [CommRing W] (α : B →+* W) (I : Ideal B) : Prop :=
  Function.Bijective (Ideal.quotientMap (I.map α) α Ideal.le_comap_map)
def varIdeal {d : ℕ} {C B : Type} [CommRing C] [CommRing B] (φ : MvPolynomial (Fin d) C →+* B) : Ideal B :=
  Ideal.span (Set.range fun j => φ (MvPolynomial.X j))
def IsCompl' {B : Type} [CommRing B] (I : Ideal B) (U : (Spec (CommRingCat.of B)).Opens) : Prop :=
  ∀ x : Spec (CommRingCat.of B), x ∈ U ↔ ¬ I ≤ (show PrimeSpectrum B from x).asIdeal
def LeafRel : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {K L : Cx R} (f : K ⟶ L),
  ConnK R F c f ↔ ∀ n < c, Subsingleton (HK R (mappingCone f) F n)
def LeafLevel : Prop := A1 → ∀ (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {E E' : Spc} (f : E ⟶ E'),
  (∀ p : ℕ, Conn R F (c - p) (disc.map (f.app (op (SimplexCategory.mk p))))) → Conn R F c f
def LeafProd : Prop := A1 → ∀ (R : Type) [CommRing R] (F : Shv R) {Y : Scheme.{0}} {ι : Type} (V : ι → Scheme.{0})
  (j : ∀ a, V a ⟶ Y) [∀ a, IsOpenImmersion (j a)], (∀ a b, a ≠ b → Disjoint (Set.range (j a)) (Set.range (j b))) →
  (∀ y : Y, ∃ a, y ∈ Set.range (j a)) → ∀ n : ℤ,
  Function.Bijective fun (x : H R (sch.obj Y) F n) (a : ι) => pull R (sch.map (j a)) F n x
def LeafLoc : Prop := A1 → A2 → A9 → ∀ (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {X : Scheme.{0}} (U : X.Opens),
  (∀ x : X, x ∉ U → ∀ W : X.Opens, x ∈ W → ∃ (Y : Scheme.{0}) (j : Y ⟶ X) (_ : IsOpenImmersion j),
    x ∈ Set.range j ∧ Set.range j ⊆ (W : Set X) ∧ Conn R F c (sch.map (j ⁻¹ᵁ U).ι)) →
  Conn R F c (sch.map U.ι)
def LeafExc : Prop := A1 → ∀ (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {U E' E : Spc} (f : U ⟶ E) [Mono f] (g : E' ⟶ E),
  (∀ (p : ℕ) (T : Scheme.{0}) (y : Sx E p T), EtLoc T fun V k =>
    (∃ u : Sx U p V, sxMap f u = sxRes k y) ∨ ∃ a : Sx E' p V, sxMap g a = sxRes k y) →
  (∀ (p : ℕ) (T : Scheme.{0}) (a b : Sx E' p T), sxMap g a = sxMap g b → EtLoc T fun V k =>
    sxRes k a = sxRes k b ∨ ∃ u : Sx U p V, sxMap f u = sxRes k (sxMap g a)) →
  (Conn R F c f ↔ Conn R F c (pullback.snd f g))
def LeafExcRing : Prop := A1 → ∀ (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {B W : Type} [CommRing B] [CommRing W]
  (α : B →+* W) (I : Ideal B), α.Etale → QIso α I → ∀ (U : (Spec (CommRingCat.of B)).Opens)
  (U' : (Spec (CommRingCat.of W)).Opens), IsCompl' I U → IsCompl' (I.map α) U' →
  (Conn R F c (sch.map U.ι) ↔ Conn R F c (sch.map U'.ι))
def LeafRoof : Prop := ∀ (d : ℕ) {C B : Type} [CommRing C] [CommRing B] (φ : MvPolynomial (Fin d) C →+* B), φ.Etale →
  ∃ (D W : Type) (_ : CommRing D) (_ : CommRing W) (_ : B →+* D) (α : B →+* W) (β : MvPolynomial (Fin d) D →+* W),
    α.Etale ∧ β.Etale ∧ (∀ j, α (φ (MvPolynomial.X j)) = β (MvPolynomial.X j)) ∧ QIso α (varIdeal φ) ∧
    QIso β (varIdeal (RingHom.id (MvPolynomial (Fin d) D)))
def LeafChartRing : Prop := ∀ (d e : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B),
  Algebra.IsStandardSmoothOfRelativeDimension (e + d) A B → Algebra.IsStandardSmoothOfRelativeDimension e A (B ⧸ I) →
  ∀ P : Ideal B, P.IsPrime → I ≤ P → ∃ g ∉ P, ∃ (C : Type) (_ : CommRing C)
    (φ : MvPolynomial (Fin d) C →+* Localization.Away g), φ.Etale ∧ I.map (algebraMap B _) = varIdeal φ
def LeafChart : Prop := ∀ {X Z S : Scheme.{0}} (p : X ⟶ S) (ι : Z ⟶ X) [IsClosedImmersion ι] (d e : ℕ)
  [SmoothOfRelativeDimension (e + d) p] [SmoothOfRelativeDimension e (ι ≫ p)] (x : X), x ∈ Set.range ι →
  ∀ W : X.Opens, x ∈ W → ∃ (B C : Type) (_ : CommRing B) (_ : CommRing C) (j : Spec (CommRingCat.of B) ⟶ X)
    (_ : IsOpenImmersion j) (φ : MvPolynomial (Fin d) C →+* B), φ.Etale ∧ x ∈ Set.range j ∧ Set.range j ⊆ (W : Set X) ∧
    ∀ y : Spec (CommRingCat.of B), j y ∈ Set.range ι ↔ varIdeal φ ≤ (show PrimeSpectrum B from y).asIdeal
def LeafNat : Prop := A1 → A5 → A7 → A9 → A10 → DivisorNaturality
def LeafProj : Prop := A1 → A5 → A7 → A9 → A10 → D1 → ∀ (q : ℕ) [NeZero q] (i : ℤ) {E : Spc} {N : ℕ}
  (V : E ⟶ ofCat (glCat N)) (V' : E ⟶ ofCat (glCat (N + 1))), Inv q E →
  ∀ s : pullback V (PGL.pr N) ⟶ pullback V' (PGL.pr (N + 1)), s ≫ pullback.fst _ _ = pullback.fst _ _ →
    s ≫ pullback.snd _ _ ≫ PGL.line (N + 1) = pullback.snd _ _ ≫ PGL.line N → Conn _ (tw q i) (2 * N) s
def LeafHI : Prop := B3 → C4 → ∀ (q : ℕ) [NeZero q] (i : ℤ) (X : Scheme.{0}), IsUnit (q : Γ(X, ⊤)) →
  Eqv _ (sch.map (𝔸(Fin 1; X) ↘ X)) (tw q i)
def LeafAff : Prop := A1 → A3 → A5 → A7 → A9 → A10 → B3 → C4 → D1 → ∀ (q : ℕ) [NeZero q] (i : ℤ) (d : ℕ) (D : Type)
  [CommRing D], IsUnit (q : D) → ∀ U : (Spec (CommRingCat.of (MvPolynomial (Fin d) D))).Opens,
  IsCompl' (varIdeal (RingHom.id (MvPolynomial (Fin d) D))) U → Conn _ (tw q i) (2 * d) (sch.map U.ι)
end LateralTheory.E.t_E6Cut


