-- Prove2me | Definitions.hex_b6.hex_cd.Def_P06_AffineNormSeparatorModel
-- name    : P06_AffineNormSeparatorModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:43:50.370438+00:00
-- url     : https://prove2.me/theorems/b6cdfff0-61ea-534f-9c31-a781700f7034
-- title:
--   Vector-valued polynomial mixtures and source formulas
-- statement:
--   For a field K and a K-vector space E, mix α F assigns to each monomial d the vector sum of coeff d (F i) times α i. Presents H c a G requires coefficientwise equality H = c + Σ a_j G_j and c outside the span of the a_j. Admits quantifies over finite presentations. A Formula is a tree with scalar and source leaves and binary addition and multiplication nodes. Every node, including each leaf occurrence, counts as one gate. Certificate requires the polynomial identity, a formula realizing the linear combination on every polynomial input, and its values at zero and at F.
-- source:
--   New Lean formalization of the first two proof paragraphs of audit P06:v3:20261218T040545Z:01 (2026-12-18, parent 2a56be8c7443b0009d9d2a05c989edd63b0ad93d; c6f91735.json SHA-256 3eaa91825b06598d3b04c9241003a0fc8838d391564b044fe5ef81df54876f58). The audit cites P06-02 event 20261218T040321Z.json at 410edc0d5e98f3a092577da5f2ace44f3947a02d. The general-field formulation and explicit formula-tree count are supplied here.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace AffineNorm
open MvPolynomial

variable {K E σ ι J : Type} [Field K] [AddCommGroup E] [Module K E]

noncomputable def mix [Fintype ι] (α : ι → E) (F : ι → MvPolynomial σ K)
    (d : σ →₀ ℕ) : E := ∑ i, coeff d (F i) • α i

def Presents [Fintype J] (H : (σ →₀ ℕ) → E) (c : E) (a : J → E)
    (G : J → MvPolynomial σ K) : Prop :=
  c ∉ Submodule.span K (Set.range a) ∧
  ∀ d, H d = coeff d (1 : MvPolynomial σ K) • c + mix a G d

def Admits (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (H : (σ →₀ ℕ) → V) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : V) (a : J → V) (G : J → MvPolynomial σ K),
    Presents H c a G

inductive Formula (K ι : Type) where
  | scalar (k : K)
  | source (i : ι)
  | add (p q : Formula K ι)
  | mul (p q : Formula K ι)

def Formula.gates : Formula K ι → ℕ
  | .scalar _ | .source _ => 1
  | .add p q | .mul p q => p.gates + q.gates + 1

noncomputable def Formula.run (Y : ι → MvPolynomial σ K) : Formula K ι → MvPolynomial σ K
  | .scalar k => C k
  | .source i => Y i
  | .add p q => p.run Y + q.run Y
  | .mul p q => p.run Y * q.run Y

def Certificate [Fintype ι] (w : ι → K) (F : ι → MvPolynomial σ K) : Prop :=
  (∑ i, C (w i) * F i) = 1 ∧
  ∃ p : Formula K ι, p.gates = 4 * Fintype.card ι + 1 ∧
    (∀ Y : ι → MvPolynomial σ K, p.run Y = ∑ i, C (w i) * Y i) ∧
    p.run (fun _ => (0 : MvPolynomial σ K)) = 0 ∧ p.run F = 1

def Statement : Prop :=
  ∀ {K E σ ι : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype ι]
      (α : ι → E) (F : ι → MvPolynomial σ K),
    (∀ {J : Type} [Fintype J] (c : E) (a : J → E) (G : J → MvPolynomial σ K),
      Presents (mix α F) c a G →
      ∃ ℓ : E →ₗ[K] K, (∀ j, ℓ (a j) = 0) ∧ ℓ c = 1 ∧ Certificate (ℓ ∘ α) F) ∧
    (Admits K (mix α F) ↔ mix α F 0 ∉ Submodule.span K (mix α F '' {d | d ≠ 0})) ∧
    (Admits K (mix α F) ↔ ∃ ℓ : E →ₗ[K] K,
      ∀ d, ℓ (mix α F d) = coeff d (1 : MvPolynomial σ K))

end AffineNorm


