-- Prove2me | Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafClCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:57.107443+00:00
-- url     : https://prove2.me/theorems/a6fe4a45-1904-561d-a093-eebb7997198b
-- title:
--   Leaf Cl Cut
-- statement:
--   Definitions and structural lemmas for Leaf Cl Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean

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
namespace LateralTheory.CohomologicalPurity.Cl
def Zc {R : Type} [CommRing R] (K : Cx R) {X : Scheme.{0}} (U : X.Opens) (n : ℤ) : AddSubgroup (Sec (K.X n) X) :=
  ((K.X n).obj.map U.ι.op).hom.toAddMonoidHom.ker ⊓ ((K.d n (n + 1)).hom.app (op X)).hom.toAddMonoidHom.ker
def Bd {R : Type} [CommRing R] (K : Cx R) {X : Scheme.{0}} (U : X.Opens) (n : ℤ) (a : Sec (K.X n) X) : Prop :=
  ∃ b : Sec (K.X (n - 1)) X, Sec.res U.ι b = 0 ∧ Sec.map (K.d (n - 1) n) b = a
abbrev rs {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}} {V W : X.Opens} (h : V ≤ W) (a : Sec G W.toScheme) :
    Sec G V.toScheme := Sec.res (X.homOfLE h) a
structure Pc {X : Scheme.{0}} (U : X.Opens) where
  Y : Scheme.{0}
  j : Y ⟶ X
  op : IsOpenImmersion j
  V : Y.Opens
  hV : V = j ⁻¹ᵁ U
abbrev Pc.res {X : Scheme.{0}} {U : X.Opens} (p : Pc U) (q : ℕ) (n i : ℤ) : Hs q (opn U) n i →+ Hs q (opn p.V) n i :=
  Hs.pull q (opnMap p.j p.V U p.hV.le) n i
def LocVan (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ) : Prop := ∀ (x : X) (W : X.Opens), x ∈ W →
  ∃ p : Pc U, x ∈ Set.range p.j ∧ Set.range p.j ⊆ W ∧ ∀ n < m, Subsingleton (Hs q (opn p.V) n i)
def Sep (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ) : Prop := ∀ s : Hs q (opn U) m i,
  (∀ x : X, x ∉ U → ∃ p : Pc U, x ∈ Set.range p.j ∧ p.res q m i s = 0) → s = 0
def Glue (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ) : Prop :=
  ∀ (A : Type) (p : A → Pc U) (s : ∀ a, Hs q (opn (p a).V) m i), (∀ x : X, x ∉ U → ∃ a, x ∈ Set.range (p a).j) →
  (∀ a b (y : (p a).Y), (p a).j y ∉ U → (p a).j y ∈ Set.range (p b).j →
    ∃ (t : Pc (p a).V) (u : t.Y ⟶ (p b).Y) (h : t.V ≤ u ⁻¹ᵁ (p b).V), t.j ≫ (p a).j = u ≫ (p b).j ∧ y ∈ Set.range t.j ∧
      t.res q m i (s a) = Hs.pull q (opnMap u t.V (p b).V h) m i (s b)) →
  ∃ c, ∀ a, (p a).res q m i c = s a
structure Frame {d : ℕ} (P : SP d) where
  B : Type
  [cr : CommRing B]
  I : Ideal B
  x : Fin d → B
  hx : Ideal.span (Set.range x) = I
  w : Spec (CommRingCat.of B) ⟶ P.X
  z : Spec (CommRingCat.of (B ⧸ I)) ⟶ P.Z
  h : off B I ≤ w ⁻¹ᵁ P.U
  cart : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) z w P.ι
attribute [instance] Frame.cr
def LeafDisc : Prop := ∀ (R : Type) [CommRing R] (K : Cx R) (n : ℤ),
  ∃ cl : ∀ P : PSh, ((free R).obj P ⟶ K.X n) → CohomologyClass ((chains R).obj (disc.obj P)) K n,
    (∀ P a b, a ≫ K.d n (n + 1) = 0 → b ≫ K.d n (n + 1) = 0 → cl P (a + b) = cl P a + cl P b) ∧
    (∀ P x, ∃ a, a ≫ K.d n (n + 1) = 0 ∧ cl P a = x) ∧
    (∀ P a, a ≫ K.d n (n + 1) = 0 → (cl P a = 0 ↔ ∃ b, b ≫ K.d (n - 1) n = a)) ∧
    ∀ (P' P : PSh) (f : P' ⟶ P) (a : (free R).obj P ⟶ K.X n), a ≫ K.d n (n + 1) = 0 →
      cpre (Cocycle.ofHom ((chains R).map (disc.map f))) K n n (zero_add n) (cl P a) = cl P' ((free R).map f ≫ a)
def LeafDict : Prop := ∀ (q : ℕ) (n i : ℤ),
  ∃ cls : ∀ {X : Scheme.{0}} (U : X.Opens), Zc (res _ (tw q i)) U n →+ Hs q (opn U) n i,
    (∀ {X : Scheme.{0}} (U : X.Opens), Function.Surjective (cls U)) ∧
    (∀ {X : Scheme.{0}} (U : X.Opens) (a : Zc (res _ (tw q i)) U n), cls U a = 0 ↔ Bd _ U n a.1) ∧
    ∀ {X' X : Scheme.{0}} (f : X' ⟶ X) (U' : X'.Opens) (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U) (a : Zc (res _ (tw q i)) U n)
      (a' : Zc (res _ (tw q i)) U' n), a'.1 = Sec.res f a.1 → Hs.pull q (opnMap f U' U h) n i (cls U a) = cls U' a'
def LeafZorn : Prop := ∀ (R : Type) [CommRing R] (G : Shv R) (X : Scheme.{0}) (N : ∀ W : X.Opens, AddSubgroup (Sec G W.toScheme)),
  (∀ (V W : X.Opens) (h : V ≤ W), ∀ a ∈ N W, rs h a ∈ N V) →
  (∀ (W : X.Opens) (a : Sec G W.toScheme), (∀ x ∈ W, ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ rs h a ∈ N V) → a ∈ N W) →
  (∀ (V W : X.Opens) (h : V ≤ W), ∀ a ∈ N V, ∃ b ∈ N W, rs h b = a) →
  ∀ (W : X.Opens) (A : Type) (V : A → X.Opens) (h : ∀ k, V k ≤ W) (a : ∀ k, Sec G (V k).toScheme),
    (∀ x ∈ W, ∃ k, x ∈ V k) → (∀ k l, rs inf_le_left (a k) - rs inf_le_right (a l) ∈ N (V k ⊓ V l)) →
    ∃ c : Sec G W.toScheme, ∀ k, rs (h k) c - a k ∈ N (V k)
def LeafFlq : Prop := ∀ (R : Type) [CommRing R] (K : Cx R), (∀ s, Injective (K.X s)) → (∀ s < 0, IsZero (K.X s)) →
  ∀ (X : Scheme.{0}) (U : X.Opens) (m : ℤ),
  (∀ n < m, ∀ (W : X.Opens), ∀ a ∈ Zc K (W.ι ⁻¹ᵁ U) n, ∀ x ∈ W,
    ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ Bd K (V.ι ⁻¹ᵁ U) n (rs h a)) →
  (∀ (W : X.Opens) (a : Sec (K.X m) W.toScheme),
    (∀ x ∈ W, ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ Bd K (V.ι ⁻¹ᵁ U) m (rs h a)) → Bd K (W.ι ⁻¹ᵁ U) m a) ∧
  ∀ (A : Type) (V : A → X.Opens) (a : ∀ k, Sec (K.X m) (V k).toScheme), (∀ k, a k ∈ Zc K ((V k).ι ⁻¹ᵁ U) m) →
    (∀ x : X, ∃ k, x ∈ V k) →
    (∀ k l, ∀ x ∈ V k, x ∈ V l → ∃ (T : X.Opens) (hk : T ≤ V k) (hl : T ≤ V l), x ∈ T ∧
      Bd K (T.ι ⁻¹ᵁ U) m (rs hk (a k) - rs hl (a l))) →
    ∃ c ∈ Zc K U m, ∀ k, Bd K ((V k).ι ⁻¹ᵁ U) m (Sec.res (V k).ι c - a k)
def LeafDesc : Prop := ∀ (q : ℕ) {X : Scheme.{0}} (U : X.Opens) (m i : ℤ), LocVan q U m i → Sep q U m i ∧ Glue q U m i
def LeafNb : Prop := A1 → ∀ (q : ℕ) {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I : Ideal A) (J : Ideal B),
  Nbhd φ I → J = I.map φ → ∀ h, Exc q (opnMap (Spec.map (CommRingCat.ofHom φ)) (off B J) (off A I) h)
def LeafVanRing : Prop := Hyp → ∀ (d q : ℕ) [NeZero q] (A : Type) [CommRing A] (I : Ideal A), Chart d A I → IsUnit (q : A) →
  ∀ n i : ℤ, n < 2 * d → Subsingleton (Hs q (opn (off A I)) n i)
def LeafVan : Prop := Hyp → ∀ (d q : ℕ) [NeZero q] (P : SP d), IsUnit (q : Γ(P.X, ⊤)) → ∀ i : ℤ, LocVan q P.U (2 * d) i
def LeafVanF : Prop := Hyp → ∀ (d q : ℕ) [NeZero q] (P : SP d), IsUnit (q : Γ(P.X, ⊤)) → ∀ F : Frame P, Etale F.w →
  ∀ i : ℤ, LocVan q (off F.B F.I) (2 * d) i
def LeafOff : Prop := ∀ (d : ℕ) (P : SP d) (F : Frame P), off F.B F.I = F.w ⁻¹ᵁ P.U
def LeafGenRing : Prop := ∀ (d : ℕ) (A : Type) [CommRing A] (I : Ideal A), I.FG → Chart d A I →
  ∃ (a : Fin d → A) (r : A), r - 1 ∈ I ∧ (∀ j, a j ∈ I) ∧ ∀ y ∈ I, r * y ∈ Ideal.span (Set.range a)
def LeafGen : Prop := ∀ (d : ℕ) (P : SP d) (x : P.X), x ∉ P.U →
  ∃ F : Frame P, IsOpenImmersion F.w ∧ x ∈ Set.range F.w
def LeafMat : Prop := ∀ (d : ℕ) (A : Type) [CommRing A] (x y : Fin d → A),
  Ideal.span (Set.range x) = Ideal.span (Set.range y) → ∀ p : PrimeSpectrum A,
  ∃ M : Matrix (Fin d) (Fin d) A, M.det ∉ p.asIdeal ∧ y = M.mulVec x
def LeafCmp : Prop := ∀ (d : ℕ) (P : SP d) (F F₀ : Frame P), IsOpenImmersion F₀.w → ∀ y, F.w y ∈ Set.range F₀.w →
  ∃ (C : Type) (_ : CommRing C) (φ : F.B →+* C) (ψ : F₀.B →+* C) (M : Matrix (Fin d) (Fin d) C),
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) ∧ y ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) ∧
    Spec.map (CommRingCat.ofHom φ) ≫ F.w = Spec.map (CommRingCat.ofHom ψ) ≫ F₀.w ∧ F.I.map φ = F₀.I.map ψ ∧
    IsUnit M.det ∧ φ ∘ F.x = M.mulVec (ψ ∘ F₀.x)
variable {d q : ℕ}
abbrev Frame.th {P : SP d} (F : Frame P) (q : ℕ) : Hs q (opn (off F.B F.I)) (2 * d) d := thom d q F.B F.I F.x F.hx
abbrev Frame.pl {P : SP d} (F : Frame P) (q : ℕ) : Hs q (opn P.U) (2 * d) d →+ Hs q (opn (off F.B F.I)) (2 * d) d :=
  Hs.pull q (opnMap F.w (off F.B F.I) P.U F.h) _ _
def Fund (q : ℕ) (P : SP d) (c : Hs q (opn P.U) (2 * d) d) : Prop := ∀ x : P.X, x ∉ P.U →
  ∃ F : Frame P, IsOpenImmersion F.w ∧ x ∈ Set.range F.w ∧ F.pl q c = F.th q
def Frame.pc (hO : LeafOff) {P : SP d} (F : Frame P) (h : IsOpenImmersion F.w) : Pc P.U := ⟨_, F.w, h, off F.B F.I, hO d P F⟩
end LateralTheory.CohomologicalPurity.Cl


