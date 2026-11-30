-- Prove2me | Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
-- name    : Development_EtaleCohomology_EtaleTrace_LCoverCut
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:20:52.059138+00:00
-- url     : https://prove2.me/theorems/94e06f65-a01f-554d-ac16-5a490038b516
-- title:
--   LCover Cut
-- statement:
--   Definitions and structural lemmas for LCover Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCoverCut.lean

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace LateralTheory.EtaleTrace.Cov
def kHom {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) : k →+* X.functionField :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom
def loc (X : Scheme.{0}) [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range
def jet (k : Type) [Field k] {K : Type} [Field K] [Algebra k K] {n : ℕ} (v : Fin n → K) (j : Fin n) : K × Ω[K⁄k] :=
  (v j, KaehlerDifferential.D k K (v j))
def Gen {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) {N : ℕ} (ι : X ⟶ PN k N)
    (v : Fin (N + 1) → X.functionField) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (f : MvPolynomial (Fin (N + 1)) k) (hf : f ∈ homogeneousSubmodule (Fin (N + 1)) k n),
    (genericPoint X ∈ ι ⁻¹ᵁ Proj.basicOpen _ f ↔ eval₂ (kHom p) v f ≠ 0) ∧
    ∀ (m : ℕ) (g : MvPolynomial (Fin (N + 1)) k) (hg : g ∈ homogeneousSubmodule (Fin (N + 1)) k (m • n))
      (h : genericPoint X ∈ ι ⁻¹ᵁ Proj.basicOpen _ f),
      (show X.functionField from X.presheaf.germ _ (genericPoint X) h (ι.app _
        (Proj.awayToSection _ f (HomogeneousLocalization.Away.mk _ hf m g hg)))) * eval₂ (kHom p) v f ^ m =
        eval₂ (kHom p) v g
structure Coord {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) {N : ℕ} (ι : X ⟶ PN k N)
    (v : Fin (N + 1) → X.functionField) : Prop where
  opens : ∀ (n : ℕ), 0 < n → ∀ f : MvPolynomial (Fin (N + 1)) k, f.IsHomogeneous n → ∀ x : X,
    (x ∈ ι ⁻¹ᵁ Proj.basicOpen _ f ↔ eval₂ (kHom p) v f ≠ 0 ∧
      ∀ g : MvPolynomial (Fin (N + 1)) k, g.IsHomogeneous n → eval₂ (kHom p) v g / eval₂ (kHom p) v f ∈ loc X x)
  range : ∀ z : X.functionField, z ∈ (ι.stalkMap (genericPoint X)).hom.range ↔
    ∃ (n : ℕ) (f g : MvPolynomial (Fin (N + 1)) k), f.IsHomogeneous n ∧ g.IsHomogeneous n ∧
      eval₂ (kHom p) v f ≠ 0 ∧ z = eval₂ (kHom p) v g / eval₂ (kHom p) v f
def PNBasic : Prop := ∀ (k : Type) [Field k] (d : ℕ),
  IsIntegral (PN k d) ∧ IsSeparated (PNto k d) ∧ LocallyOfFiniteType (PNto k d)
def GenIn : Prop := ∀ (k : Type) [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (N : ℕ) (ι : X ⟶ PN k N),
  ι ≫ PNto k N = p → ∃ (v : Fin (N + 1) → X.functionField) (i : Fin (N + 1)), v i = 1 ∧ Gen p ι v
def GenOut : Prop := ∀ (k : Type) [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (N : ℕ)
  (w : Fin (N + 1) → X.functionField), (∀ x : X, ∃ i, w i ≠ 0 ∧ ∀ j, w j / w i ∈ loc X x) →
  ∃ π : X ⟶ PN k N, π ≫ PNto k N = p ∧ Gen p π w
def GenUse : Prop := ∀ (k : Type) [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (N : ℕ) (ι : X ⟶ PN k N)
  (v : Fin (N + 1) → X.functionField), Gen p ι v → Coord p ι v
def JetSpan : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (v : Fin n → K) (i : Fin n), v i = 1 →
  (∀ z : K, ∃ f g : MvPolynomial (Fin n) k, z = aeval v g / aeval v f) →
  Submodule.span K (Set.range (jet k v)) = ⊤ ∧ Algebra.EssFiniteType k K
def TrdegLe : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K],
  Algebra.trdeg k K ≤ (Module.finrank K Ω[K⁄k] : ℕ)
def HomRel : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (d : ℕ), Algebra.trdeg k K ≤ (d : ℕ) →
  ∀ (n : ℕ), d + 1 < n → ∀ v : Fin n → K, ∃ (m : ℕ) (F : MvPolynomial (Fin n) k), F ≠ 0 ∧ F.IsHomogeneous m ∧ aeval v F = 0
def Step : Prop := ∀ (k K : Type) [Field k] [Infinite k] [Field K] [Algebra k K] (n : ℕ) (v : Fin (n + 1) → K)
  (m : ℕ) (F : MvPolynomial (Fin (n + 1)) k), F ≠ 0 → F.IsHomogeneous m → aeval v F = 0 → ¬ LinearIndependent K (jet k v) →
  ∃ w : Fin n → K, (∀ i, w i ∈ Submodule.span k (Set.range v)) ∧
    Submodule.span K (Set.range (jet k w)) = Submodule.span K (Set.range (jet k v)) ∧
    ∀ O : Subring K, IsLocalRing O → (∀ c : k, algebraMap k K c ∈ O) → (∃ i, v i ≠ 0 ∧ ∀ j, v j / v i ∈ O) →
      ∃ i, w i ≠ 0 ∧ ∀ j, v j / w i ∈ O
def Project : Prop := ∀ (k K : Type) [Field k] [Infinite k] [Field K] [Algebra k K] (d : ℕ), Module.finrank K Ω[K⁄k] = d →
  Algebra.trdeg k K ≤ (d : ℕ) → ∀ (n : ℕ) (v : Fin n → K), Submodule.span K (Set.range (jet k v)) = ⊤ →
  ∃ w : Fin (d + 1) → K, (∀ i, w i ∈ Submodule.span k (Set.range v)) ∧
    Submodule.span K (Set.range (jet k w)) = ⊤ ∧ LinearIndependent K (jet k w) ∧
    ∀ O : Subring K, IsLocalRing O → (∀ c : k, algebraMap k K c ∈ O) → (∃ i, v i ≠ 0 ∧ ∀ j, v j / v i ∈ O) →
      ∃ i, w i ≠ 0 ∧ ∀ j, v j / w i ∈ O
def JetIndep : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (n : ℕ) (w : Fin n → K),
  LinearIndependent K (jet k w) → ∀ (m : ℕ) (F : MvPolynomial (Fin n) k), F.IsHomogeneous m → aeval w F = 0 → F = 0
def JetUnram : Prop := ∀ (k K O : Type) [Field k] [Field K] [Algebra k K] [CommRing O] (φ : O →+* K) (n : ℕ) (w : Fin n → K)
  (i : Fin n), w i ≠ 0 → Submodule.span K (Set.range (jet k w)) = ⊤ → (∀ c : k, algebraMap k K c ∈ φ.range) →
  (∀ j, w j / w i ∈ φ.range) → φ.FormallyUnramified
def FieldDim : Prop := ∀ (k : Type) [Field k] (d : ℕ) {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k),
  SmoothOfRelativeDimension d p → letI := (kHom p).toAlgebra; Module.finrank X.functionField Ω[X.functionField⁄k] = d
def FinSurj : Prop := ∀ (k : Type) [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k), IsProper p →
  ∀ (N d : ℕ) (ι : X ⟶ PN k N) (π : X ⟶ PN k d) (v : Fin (N + 1) → X.functionField) (w : Fin (d + 1) → X.functionField),
  IsClosedImmersion ι → π ≫ PNto k d = p → Coord p ι v → Coord p π w →
  (∀ i, ∃ c : Fin (N + 1) → k, w i = ∑ j, kHom p (c j) * v j) →
  (∀ x : X, ∃ i, w i ≠ 0 ∧ ∀ j, v j / w i ∈ loc X x) →
  (∀ (m : ℕ) (F : MvPolynomial (Fin (d + 1)) k), F.IsHomogeneous m → eval₂ (kHom p) w F = 0 → F = 0) →
  IsFinite π ∧ Surjective π
def Fibre : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] {X P : Scheme.{0}} [IsIntegral X] [IsIntegral P] (p : X ⟶ S k)
  (r : P ⟶ S k) (π : X ⟶ P), π ≫ r = p → LocallyOfFiniteType r → IsFinite π → Surjective π →
  (π.stalkMap (genericPoint X)).hom.FormallyUnramified → ∃ t : Pt r, Etale (equalizer.ι π (p ≫ t.1) ≫ p)
end LateralTheory.EtaleTrace.Cov
end


