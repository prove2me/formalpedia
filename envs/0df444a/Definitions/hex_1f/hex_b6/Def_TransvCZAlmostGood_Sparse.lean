-- Prove2me | Definitions.hex_1f.hex_b6.Def_TransvCZAlmostGood_Sparse
-- name    : TransvCZAlmostGood_Sparse
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:46.184364+00:00
-- url     : https://prove2.me/theorems/1fb6625b-dc72-5cc5-b642-3e1171d0a808
-- title:
--   Sparse families of cell complexes, sparse operators and sparse tensors
-- statement:
--   A family $\{X_n\}$ of cell complexes is **sparse** if there is a constant $w$ such that every $k$-cell of every $X_n$ is joined to at most $w$ cells of dimension $k+1$ and at most $w$ of dimension $k-1$.
--
--   For operators on (co)chains: a linear map between scalar (co)chain spaces is sparse with constant $w$ if every row and column of its matrix has at most $w$ nonzero entries; a product of (co)chains is sparse if every output cell depends on at most $w$ cells of each input and every input cell influences at most $w$ output cells; a trilinear form is a sparse tensor if it is a sum of local trilinear terms over cell triples in which every cell of every slot occurs at most $w$ times.
--
--   **Formalization Note** The operator notions make precise "sparse" in Proposition 3.15 and "sparse tensor" in Section 3.3; they are at the level of cells (with bounded stalk dimensions they imply the entrywise notions).
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Definition 2.5, p. 5; Proposition 3.15, p. 16; Section 3.3, p. 17

import Mathlib
import Definitions.hex_db.hex_08.Def_TransvCZAlmostGood_CellPoset

namespace TransvCZAlmostGood

open Classical

/-- A family of cell complexes `{X_n}` is **sparse with constant `w`** (Definition 2.5, Li–Li–Liu,
arXiv:2604.01874v2, p. 5): every `k`-cell of every `X_n` is joined to at most `w` cells of dimension
`k + 1` and at most `w` cells of dimension `k - 1`. -/
def SparseFamily (X : ℕ → Type) [∀ n, PartialOrder (X n)] [∀ n, Fintype (X n)]
    [∀ n, CellPoset (X n)] (w : ℕ) : Prop :=
  ∀ n (σ : X n), (Finset.univ.filter (fun τ => Joined σ τ)).card ≤ w ∧
    (Finset.univ.filter (fun τ => Joined τ σ)).card ≤ w

/-- A linear map between scalar (co)chain spaces is **sparse with constant `w`**: every row and every
column of its matrix has at most `w` nonzero entries. -/
def LinSparse {A B : Type} [Fintype A] [Fintype B] {K : Type} [Field K]
    (L : (A → K) →ₗ[K] (B → K)) (w : ℕ) : Prop :=
  (∀ b, (Finset.univ.filter (fun a => L (Pi.single a 1) b ≠ 0)).card ≤ w) ∧
    ∀ a, (Finset.univ.filter (fun b => L (Pi.single a 1) b ≠ 0)).card ≤ w

/-- A (bilinear) product of (co)chains is **sparse with constant `w`**: each output cell `c` depends
only on the inputs at at most `w` cells of each argument (`S₁ c`, `S₂ c`), and each input cell lies in
the dependency set of at most `w` output cells. -/
def BilinSparse {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {M : A → Type} {N : B → Type} {R : C → Type}
    (f : ((a : A) → M a) → ((b : B) → N b) → ((c : C) → R c)) (w : ℕ) : Prop :=
  ∃ (S₁ : C → Finset A) (S₂ : C → Finset B),
    (∀ c, (S₁ c).card ≤ w ∧ (S₂ c).card ≤ w) ∧
    (∀ a, (Finset.univ.filter (fun c => a ∈ S₁ c)).card ≤ w) ∧
    (∀ b, (Finset.univ.filter (fun c => b ∈ S₂ c)).card ≤ w) ∧
    ∀ c α α' β β', (∀ a ∈ S₁ c, α a = α' a) → (∀ b ∈ S₂ c, β b = β' b) → f α β c = f α' β' c

/-- A trilinear form on (co)chains is a **sparse tensor with constant `w`**: it is a sum of local
trilinear terms `t_{abc}(α(a), β(b), θ(c))` over a set `R` of cell triples in which every cell of
every slot occurs in at most `w` triples. -/
def TriFormSparse {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {K : Type} [Field K]
    {M₁ : A → Type} {M₂ : B → Type} {M₃ : C → Type}
    [∀ a, AddCommGroup (M₁ a)] [∀ a, Module K (M₁ a)]
    [∀ b, AddCommGroup (M₂ b)] [∀ b, Module K (M₂ b)]
    [∀ c, AddCommGroup (M₃ c)] [∀ c, Module K (M₃ c)]
    (T : ((a : A) → M₁ a) → ((b : B) → M₂ b) → ((c : C) → M₃ c) → K) (w : ℕ) : Prop :=
  ∃ (R : Finset (A × B × C)) (t : ∀ a b c, M₁ a →ₗ[K] M₂ b →ₗ[K] M₃ c →ₗ[K] K),
    (∀ α β θ, T α β θ = ∑ r ∈ R, t r.1 r.2.1 r.2.2 (α r.1) (β r.2.1) (θ r.2.2)) ∧
    (∀ a, (R.filter (fun r => r.1 = a)).card ≤ w) ∧
    (∀ b, (R.filter (fun r => r.2.1 = b)).card ≤ w) ∧
    ∀ c, (R.filter (fun r => r.2.2 = c)).card ≤ w

end TransvCZAlmostGood


