-- Prove2me | Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:13:06.583807+00:00
-- url     : https://prove2.me/theorems/44da538f-814a-442a-b745-7eb90716e911
-- title:
--   Same Generic Symm
-- statement:
--   Definitions and structural lemmas for Same Generic Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SameGenericSymm.lean

import Mathlib
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_31.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ScaledRankOneLeStandardRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u
section Statements
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable (Ω : Type*) [Field Ω] [Algebra O Ω]
variable {K : Type} [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
def NumbersCommuteVertical.Statement : Prop :=
  ∀ I : IFamily (kap O) ι, IsFieldIntersection I →
    ∀ (P : Ideal (MRingOver O ι)) (n : ℕ) (L : Fin n → K → ℤ) (b b' : K → ℤ)
      (f g f' g' : MRingOver O ι),
      IsModelOver O P (n + 1) → IsVertDiv O P b f g → IsVertDiv O P b' f' g' →
      vEval O (fun G => I G (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L b')) (ratCyc O P f g) =
        vEval O (fun G => I G (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L b)) (ratCyc O P f' g')
def TwoExpansionsAgree.Statement : Prop :=
  ∀ (x : (Σ k, ι k) → Ω) (d N : ℕ) (V : Type u) [AddCommGroup V] [Module Ω V]
    (E E' : ChartBundle O (mseg x) N V),
    IsModelOver O (mcIdeal O x) d → SameGeneric O x E E' →
    ∀ (φ₁ φ₂ : FlagPair O x E E') (I : IFamily (kap O) ι), IsFieldIntersection I →
    ∀ G : MvPolynomial (Fin N) ℤ, G.IsSymmetric →
    ∀ (r : ℕ) (y y' : Fin r → K → ℤ) (f g : Fin r → MRingOver O ι),
      (∀ l, IsVertDiv O (mcIdeal O x) (y l - y' l) (f l) (g l)) →
    ∀ (c : ℕ) (Q : MvPolynomial (Fin r) ℤ), c ≤ d + 1 → G.IsHomogeneous c →
      Q.IsHomogeneous (d + 1 - c) →
      pairNum O I (mcIdeal O x) d (Fin.append φ₁.deg y) (Fin.append φ₁.deg' y')
          (Fin.append φ₁.f f) (Fin.append φ₁.g g) (rename (Fin.castAdd r) G * rename (Fin.natAdd N) Q) =
        pairNum O I (mcIdeal O x) d (Fin.append φ₂.deg y) (Fin.append φ₂.deg' y')
          (Fin.append φ₂.f f) (Fin.append φ₂.g g) (rename (Fin.castAdd r) G * rename (Fin.natAdd N) Q)
def B0.Statement : Prop :=
  ∀ (x : (Σ k, ι k) → Ω) (d N : ℕ) (V : Type u) [AddCommGroup V] [Module Ω V]
    (E E' : ChartBundle O (mseg x) N V),
    IsModelOver O (mcIdeal O x) d → SameGeneric O x E E' →
    ∀ (F₁ F₂ : FlagModel O x d N E E') (I₁ : IFamily (kap O) (Sum.elim ι F₁.ι'))
      (I₂ : IFamily (kap O) (Sum.elim ι F₂.ι')), IsFieldIntersection I₁ → IsFieldIntersection I₂ →
    ∀ G : MvPolynomial (Fin N) ℤ, G.IsSymmetric →
    ∀ (r : ℕ) (y y' : Fin r → K → ℤ) (f g : Fin r → MRingOver O ι),
      (∀ l, IsVertDiv O (mcIdeal O x) (y l - y' l) (f l) (g l)) →
    ∀ (c : ℕ) (Q : MvPolynomial (Fin r) ℤ), c ≤ d + 1 → G.IsHomogeneous c →
      Q.IsHomogeneous (d + 1 - c) →
      F₁.value O I₁ G y y' f g Q = F₂.value O I₂ G y y' f g Q
def Ba.Statement : Prop :=
  ∀ (x : (Σ k, ι k) → Ω) (d N : ℕ) (V : Type u) [AddCommGroup V] [Module Ω V]
    (E E' E'' : ChartBundle O (mseg x) N V),
    IsModelOver O (mcIdeal O x) d → SameGeneric O x E E' → SameGeneric O x E' E'' →
    ∀ (k : ℕ), 1 ≤ k → k ≤ d + 1 → ∀ (q : ℕ) (L : Fin q → K → ℤ) (Q : MvPolynomial (Fin q) ℤ),
      Q.IsHomogeneous (d + 1 - k) →
      ck O x d N E E'' k L Q = ck O x d N E E' k L Q + ck O x d N E' E'' k L Q ∧
        ck O x d N E' E k L Q = -ck O x d N E E' k L Q
def Bb.Statement : Prop :=
  ∀ (x : (Σ k, ι k) → Ω) (d N N₁ N₂ : ℕ) (V V₁ V₂ : Type u) [AddCommGroup V] [Module Ω V]
    [AddCommGroup V₁] [Module Ω V₁] [AddCommGroup V₂] [Module Ω V₂]
    (E E' : ChartBundle O (mseg x) N V) (i : V₁ →ₗ[Ω] V) (p : V →ₗ[Ω] V₂)
    (E₁ E₁' : ChartBundle O (mseg x) N₁ V₁) (E₂ E₂' : ChartBundle O (mseg x) N₂ V₂),
    IsModelOver O (mcIdeal O x) d → SameGeneric O x E E' → IsSubQuot O x E i p E₁ E₂ →
    IsSubQuot O x E' i p E₁' E₂' →
    ∀ (k : ℕ), 1 ≤ k → k ≤ d + 1 → ∀ (q : ℕ) (L : Fin q → K → ℤ) (Q : MvPolynomial (Fin q) ℤ),
      Q.IsHomogeneous (d + 1 - k) →
      ck O x d N E E' k L Q = ck O x d N₁ E₁ E₁' k L Q + ck O x d N₂ E₂ E₂' k L Q
def Bc.Statement : Prop :=
  (∀ (x : (Σ k, ι k) → Ω) (d N N₁ : ℕ) (V V₁ : Type u) [AddCommGroup V] [Module Ω V]
    [AddCommGroup V₁] [Module Ω V₁] (E E' : ChartBundle O (mseg x) N V)
    (E₁ E₁' : ChartBundle O (mseg x) N₁ V₁),
    IsModelOver O (mcIdeal O x) d → SameGeneric O x E E' → LatLE O x E' E →
    SameGeneric O x E₁ E₁' → LatLE O x E₁' E₁ → QuotIso O x E E' E₁ E₁' →
    ∀ (k : ℕ), 1 ≤ k → k ≤ d + 1 → ∀ (q : ℕ) (L : Fin q → K → ℤ) (Q : MvPolynomial (Fin q) ℤ),
      Q.IsHomogeneous (d + 1 - k) → ck O x d N E E' k L Q = ck O x d N₁ E₁ E₁' k L Q) ∧
  (∀ (x : (Σ k, ι k) → Ω) (d N : ℕ) (V : Type u) [AddCommGroup V] [Module Ω V]
    (E E' E'' : ChartBundle O (mseg x) N V),
    IsModelOver O (mcIdeal O x) d → SameGeneric O x E E' → SameGeneric O x E E'' →
    LatLE O x E' E'' → LatLE O x E'' E →
    ∀ (k : ℕ), 1 ≤ k → k ≤ d + 1 → ∀ (q : ℕ) (L : Fin q → K → ℤ) (Q : MvPolynomial (Fin q) ℤ),
      Q.IsHomogeneous (d + 1 - k) →
      ck O x d N E E' k L Q = ck O x d N E E'' k L Q + ck O x d N E'' E' k L Q) ∧
  (∀ (x : (Σ k, ι k) → Ω) (d N : ℕ) (V : Type u) [AddCommGroup V] [Module Ω V]
    (E E' : ChartBundle O (mseg x) N V),
    IsModelOver O (mcIdeal O x) d → SameGeneric O x E E' →
    ∀ (Ω₁ : Type u) [Field Ω₁] [Algebra O Ω₁] [Algebra Ω Ω₁] [IsScalarTower O Ω Ω₁] (K' : Type)
      [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (z : (Σ k, ι' k) → Ω₁),
      IsModelOver O (mcIdeal O (bcCoord x z)) d →
    ∀ (V₁ : Type u) [AddCommGroup V₁] [Module Ω₁ V₁] [Module Ω V₁] [IsScalarTower Ω Ω₁ V₁]
      (bc : V →ₗ[Ω] V₁), IsBaseChange Ω₁ bc →
    ∀ (E₁ E₁' : ChartBundle O (mseg (bcCoord x z)) N V₁),
      IsPullBC O x z bc E E₁ → IsPullBC O x z bc E' E₁' →
    ∀ (k : ℕ), 1 ≤ k → k ≤ d + 1 → ∀ (q : ℕ) (L : Fin q → K → ℤ) (Q : MvPolynomial (Fin q) ℤ),
      Q.IsHomogeneous (d + 1 - k) →
      ck O (bcCoord x z) d N E₁ E₁' k (fun j => pullDeg (K' := K') (L j)) Q =
        (modelDeg O x z : ℤ) * ck O x d N E E' k L Q)
def Bd.Statement : Prop :=
  ∀ (x : (Σ k, ι k) → Ω) (d N : ℕ) (V : Type u) [AddCommGroup V] [Module Ω V]
    (E E' : ChartBundle O (mseg x) N V) (g : O), g ≠ 0 →
    IsModelOver O (mcIdeal O x) d →
    (∀ s, mseg x s ≠ 0 → ∀ v, v ∈ E'.lat s ↔ ∃ e ∈ E.lat s, v = algebraMap O Ω g • e) →
    ∀ (k : ℕ), 1 ≤ k → k ≤ d + 1 → ∀ (q : ℕ) (L : Fin q → K → ℤ) (Q : MvPolynomial (Fin q) ℤ),
      Q.IsHomogeneous (d + 1 - k) →
      ck O x d N E E' k L Q = (k : ℤ) * rootNum O x d N E (psum (Fin N) ℤ (k - 1)) L Q g ∧
        ∀ (m n : ℕ) (h w : O), IsUnit w → 1 ≤ m → g ^ m = w * h ^ n →
          (m : ℤ) * rootNum O x d N E (psum (Fin N) ℤ (k - 1)) L Q g =
            (n : ℤ) * rootNum O x d N E (psum (Fin N) ℤ (k - 1)) L Q h
def BlowUpLemma.Statement : Prop :=
  ∀ (x : (Σ k, ι k) → Ω) (d N N₁ : ℕ) (V V₁ : Type u) [AddCommGroup V] [Module Ω V]
    [AddCommGroup V₁] [Module Ω V₁] (E E' : ChartBundle O (mseg x) N V)
    (E₁ E₁' : ChartBundle O (mseg x) N₁ V₁) (p : ℕ), p.Prime →
    ∀ (g w : O), IsUnit w → g ^ p = w * (p : O) →
    IsModelOver O (mcIdeal O x) d → SameGeneric O x E E' → LatLE O x E' E →
    (∀ s, mseg x s ≠ 0 → ∀ v ∈ E.lat s, algebraMap O Ω g • v ∈ E'.lat s) →
    SameGeneric O x E₁ E₁' → LatLE O x E₁' E₁ →
    ∀ ψ : (∀ k, ι k) → V → V₁, IsFrobPres O p x E E' E₁ E₁' ψ →
    ∀ (k : ℕ), 1 ≤ k → k ≤ d + 1 → ∀ (q : ℕ) (L : Fin q → K → ℤ) (Q : MvPolynomial (Fin q) ℤ),
      Q.IsHomogeneous (d + 1 - k) →
      ck O x d N₁ E₁ E₁' k L Q = (p : ℤ) ^ k * ck O x d N E E' k L Q
end Statements
section FieldStatements
variable (F : Type*) [Field F] (Ω : Type*) [Field Ω] [Algebra F Ω]
variable {K : Type} [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
def Segre.Statement : Prop :=
  ∀ (x : (Σ k, ι k) → Ω) (e : ℕ), IsProjVarF (mcIdeal F x) e →
    ∀ (N : ℕ), 0 < N → ∀ (E : Type u) [AddCommGroup E] [Module Ω E]
      (B : ChartBundle F (mseg x) N E) (fl : FullFlag F x B) (bas : Module.Basis (Fin N) Ω E)
      (tw : K → ℤ) (M : ℕ) (φ : Fin M → Module.Dual Ω E), IsDualGen F x B tw φ →
    ∀ (I₀ : IFamily F ι) (I₁ : IFamily F (Sum.elim ι fun _ : Unit => Fin M)),
      IsFieldIntersection I₀ → IsFieldIntersection I₁ →
    ∀ (m n : ℕ) (h : m + n = N - 1 + e) (Y : Fin n → K → ℤ),
      I₁ (mcIdeal F (peCoord x bas φ)) (N - 1 + e)
          (fun j => Fin.append (fun _ : Fin m => zetaDeg tw)
            (fun j => pullDeg (K' := Unit) (Y j)) (Fin.cast h.symm j)) =
        polyNum I₀ (mcIdeal F x) e (Fin.append fl.deg Y) (segrePoly N m n)
def ProjectiveBundleNumbers.Statement : Prop :=
  ∀ (x : (Σ k, ι k) → Ω) (e : ℕ), IsProjVarF (mcIdeal F x) e →
    ∀ (N : ℕ), 0 < N → ∀ (E : Type u) [AddCommGroup E] [Module Ω E]
      (B : ChartBundle F (mseg x) N E) (fl : FullFlag F x B) (bas : Module.Basis (Fin N) Ω E)
      (tw : K → ℤ) (M : ℕ) (φ : Fin M → Module.Dual Ω E), IsDualGen F x B tw φ →
    ∀ (I₀ : IFamily F ι) (I₁ : IFamily F (Sum.elim ι fun _ : Unit => Fin M)),
      IsFieldIntersection I₀ → IsFieldIntersection I₁ →
    ∀ (a : ℤ) (n : ℕ), -((N : ℤ) - 1) ≤ a → (n : ℤ) = e - a → ∀ (Y : Fin n → K → ℤ)
      (h : (N - 1 + a).toNat + n = N - 1 + e),
      I₁ (mcIdeal F (peCoord x bas φ)) (N - 1 + e)
          (fun j => Fin.append (fun _ : Fin (N - 1 + a).toNat => zetaDeg tw)
            (fun j => pullDeg (K' := Unit) (Y j)) (Fin.cast h.symm j)) =
        polyNum I₀ (mcIdeal F x) e (Fin.append fl.deg Y) (segrePoly N (N - 1 + a).toNat n)
def SegreFlagIndep.Statement : Prop :=
  ∀ (x : (Σ k, ι k) → Ω) (e : ℕ), IsProjVarF (mcIdeal F x) e →
    ∀ (N : ℕ) (E : Type u) [AddCommGroup E] [Module Ω E] (B : ChartBundle F (mseg x) N E)
      (fl₁ fl₂ : FullFlag F x B) (I₀ : IFamily F ι), IsFieldIntersection I₀ →
    ∀ G : MvPolynomial (Fin N) ℤ, G.IsSymmetric → ∀ (c n : ℕ) (Y : Fin n → K → ℤ),
      G.IsHomogeneous c → c + n = e →
      polyNum I₀ (mcIdeal F x) e (Fin.append fl₁.deg Y)
          (rename (Fin.castAdd n) G * ∏ j : Fin n, X (Fin.natAdd N j)) =
        polyNum I₀ (mcIdeal F x) e (Fin.append fl₂.deg Y)
          (rename (Fin.castAdd n) G * ∏ j : Fin n, X (Fin.natAdd N j))
end FieldStatements
section Inhabitants
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
theorem unif_sq_frac_ne : algebraMap O (FractionRing O) (unif O * unif O) ≠ 0 :=
  (map_ne_zero_iff _ (frac_inj O)).mpr (mul_ne_zero (unif_ne_zero O) (unif_ne_zero O))
end Inhabitants
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles


