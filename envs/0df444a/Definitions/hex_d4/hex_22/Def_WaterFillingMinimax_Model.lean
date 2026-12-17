-- Prove2me | Definitions.hex_d4.hex_22.Def_WaterFillingMinimax_Model
-- name    : WaterFillingMinimax_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:56.468085+00:00
-- url     : https://prove2.me/theorems/d422aa3f-e67c-5c88-a8ce-b741e05e48d8
-- title:
--   The online allocation game: requests, $\Delta(N,q)$, $\Delta(E)$, $\mathcal E_{n,m,q}$, nested sequences, Schur-monotone objectives and $\mathrm{OPT}(E)$
-- statement:
--   There are $n$ offline nodes $[n]$ and $m$ online nodes arriving in the order $t=1,\dots,m$. Online node $t$ is a **request** $(N_t,q_t)$: a neighbourhood $N_t\subseteq[n]$ of compatible offline nodes and a divisible quantity $q_t$. A **request sequence** is $E=((N_t,q_t))_{t\in[m]}$.
--
--   1. $\Delta(N,q)=\{x\in\mathbb R^n_{\ge0}: x(i)=0\ \forall i\notin N,\ \sum_i x(i)=q\}$ is the set of feasible allocations of a request (compatibility and full distribution). $\Delta(E)$, the Minkowski sum of the $\Delta(N_t,q_t)$, is the set of feasible load vectors $\sum_t x_t$.
--   2. $\mathcal E_{n,m,q}$ is the set of sequences with $q_t>0$ for every $t$ and $\sum_t q_t=q$; we also require $N_t\neq\emptyset$, since otherwise $\Delta(N_t,q_t)=\emptyset$ and no policy can play.
--   3. (Definition 1) $E$ is **nested** if $N_1\supseteq N_2\supseteq\cdots\supseteq N_m$; $\mathcal E^{\mathrm{nest}}_{n,m,q}$ is the set of nested sequences in $\mathcal E_{n,m,q}$.
--   4. $\Gamma_i(E)=\{t: i\in N_t\}$ and $\mu_i=\max(\Gamma_i(E)\cup\{0\})$, the last online neighbour of $i$.
--   5. (Definition 2) Majorization $x\preceq y$ is the published `RetailVariety.Fashion.Majorized`: equal totals and the sums of the $k$ largest entries of $x$ at most those of $y$. $x\sim y$ means $x\preceq y$ and $y\preceq x$.
--   6. (Definition 3) On $\mathbb R^n_{\ge0}$, $f$ is **Schur-concave** if $x\preceq y\Rightarrow f(x)\ge f(y)$ and $g$ is **Schur-convex** if $x\preceq y\Rightarrow g(x)\le g(y)$. Symmetry (permutation invariance) and nonnegativity are also taken on the orthant.
--   7. (Fact 2) $\mathrm{OPT}(E)$ is the feasible load $\ell^*\in\Delta(E)$ with $\ell^*\preceq\ell$ for all $\ell\in\Delta(E)$, chosen when it exists (Fact 2 shows it exists and is unique).
--   8. $x^{\uparrow}$ is the increasing rearrangement of $x$.
--
--   **Formalization Note** Offline nodes are `Fin n` and online nodes `Fin m`, both 0-based. The bare sequence type allows $q_t\ge0$; this is only used for the Theorem 3 boundary repair (zero-quantity nodes). $\mu_i$ is kept 1-based (`lastNbr`).
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, p. 4 (notation), p. 5 (Section 2.1.1, Definition 1), p. 6 (Definition 2), p. 7 (Definition 3, Fact 2)

import Mathlib
import Definitions.hex_3f.hex_25.Def_RetailVariety_Fashion_Majorization

/-!
# The online allocation game: request sequences, feasible loads, majorization and `OPT`

Banerjee, Deo-Campo Vuong and Kleinberg, *Water-Filling is Universally Minimax Optimal*,
arXiv:2603.26893v1: Section 2 (p. 4, notation), Section 2.1.1 (p. 5, the allocation game,
`Δ(N_t, q_t)`, `Δ(E)`, Definition 1), Section 2.2 (p. 6, Definition 2), Section 2.2.1 (p. 7,
Definition 3), Section 2.2.2 (p. 7, Fact 2: `OPT(E)`).

* Offline nodes `[n]` are `Fin n` (0-based); online nodes `t ∈ [m]` are `Fin m` (0-based, so the
  paper's node `t` is `⟨t - 1, _⟩`).
* A request `(N_t, q_t)` is a `Request n`: a neighbourhood `N ⊆ [n]` and a quantity `q : ℝ`.
  A request sequence is `E : Fin m → Request n`. The paper's class `E_{n,m,q}` is `seqClass n m q`:
  every quantity is positive, every neighbourhood is non-empty (otherwise `Δ(N_t, q_t) = ∅` and no
  policy can play, see the Formalization Note) and the quantities sum to `q`. The bare type admits
  `q_t ≥ 0`, which is only used for the boundary repair of Theorem 3 (Algorithm 3 can produce
  zero quantities when an offline node has no neighbour).
* Majorization is the published `RetailVariety.Fashion.Majorized x y` (`x ⪯ y`: `x` is majorized
  by `y`, i.e. more equitable), which is the paper's Definition 2 on `ℝⁿ` (equal totals, top-`k`
  sums dominated). Every majorization in this mission is between load vectors, which are
  nonnegative, so it adds no condition. `x ∼ y` is `MajEquiv x y` (both directions).
* Objectives live on `ℝⁿ_{≥0}`: Schur-concavity, Schur-convexity, symmetry and nonnegativity
  quantify over nonnegative vectors only.
* `OPT E` is the unique majorization-minimal feasible load (Fact 2), chosen by `Classical.choose`
  from `∃ ℓ, IsOPT E ℓ` (and `0` if no such load exists, which Fact 2 rules out for every
  playable sequence).
-/

namespace WaterFillingMinimax

open Finset

/-- An online node (request) `(N, q)`: the set `N ⊆ [n]` of compatible offline nodes and the
divisible quantity `q` (p. 5). -/
structure Request (n : ℕ) where
  /-- the neighbourhood `N_t ⊆ [n]` -/
  N : Finset (Fin n)
  /-- the quantity `q_t` -/
  q : ℝ

/-- Nonnegative vectors `x ∈ ℝⁿ_{≥0}`. -/
def Nonneg {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ i, 0 ≤ x i

/-- `Δ(N, q)` (p. 5): the feasible allocations of a request `(N, q)`: nonnegative vectors that
vanish outside `N` (compatibility) and sum to `q` (full distribution). -/
def feasibleSet {n : ℕ} (N : Finset (Fin n)) (q : ℝ) : Set (Fin n → ℝ) :=
  {x | Nonneg x ∧ (∀ i, i ∉ N → x i = 0) ∧ ∑ i, x i = q}

/-- A feasible allocation sequence `(x_t)_{t ∈ [m]}` on `E`: `x_t ∈ Δ(N_t, q_t)` for every `t`. -/
def FeasibleAlloc {n m : ℕ} (E : Fin m → Request n) (x : Fin m → Fin n → ℝ) : Prop :=
  ∀ t, x t ∈ feasibleSet (E t).N (E t).q

/-- `Δ(E)` (p. 5): the Minkowski sum of the `Δ(N_t, q_t)`, i.e. the load vectors `Σ_t x_t` of
feasible allocation sequences. -/
def loadSet {n m : ℕ} (E : Fin m → Request n) : Set (Fin n → ℝ) :=
  {ℓ | ∃ x : Fin m → Fin n → ℝ, FeasibleAlloc E x ∧ ℓ = ∑ t, x t}

/-- A playable request: non-empty neighbourhood and positive quantity. -/
def Request.Valid {n : ℕ} (r : Request n) : Prop := r.N.Nonempty ∧ 0 < r.q

/-- Membership in `E_{n,m,q}` (p. 5): every online node has a non-empty neighbourhood and a
positive quantity, and the quantities sum to `q`. -/
def InSeqClass {n m : ℕ} (q : ℝ) (E : Fin m → Request n) : Prop :=
  (∀ t, (E t).Valid) ∧ ∑ t, (E t).q = q

/-- `E_{n,m,q}` as a set of sequences `Fin m → Request n`. -/
def seqClass (n m : ℕ) (q : ℝ) : Set (Fin m → Request n) := {E | InSeqClass q E}

/-- Definition 1 (p. 5): `E` is nested if `N_1 ⊇ N_2 ⊇ ⋯ ⊇ N_m`. -/
def IsNested {n m : ℕ} (E : Fin m → Request n) : Prop :=
  ∀ s t : Fin m, s ≤ t → (E t).N ⊆ (E s).N

/-- `E^nest_{n,m,q}` (Definition 1): nested sequences in `E_{n,m,q}`. -/
def nestClass (n m : ℕ) (q : ℝ) : Set (Fin m → Request n) := {E | InSeqClass q E ∧ IsNested E}

/-- `Γ_i(E) = {t ∈ [m] | i ∈ N_t}` (p. 4): the online neighbours of offline node `i`. -/
def Gamma {n m : ℕ} (E : Fin m → Request n) (i : Fin n) : Finset (Fin m) :=
  univ.filter (fun t => i ∈ (E t).N)

/-- `μ_i = max(Γ_i(E) ∪ {0})` (Definition 5, p. 12) as a 1-based index: the (1-based) arrival
number of the last online neighbour of `i`, and `0` if `i` has no neighbour. -/
def lastNbr {n m : ℕ} (E : Fin m → Request n) (i : Fin n) : ℕ :=
  (Gamma E i).sup (fun t => t.val + 1)

/-- `x ∼ y` (Definition 2, p. 6): `x` and `y` majorize each other. -/
def MajEquiv {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  RetailVariety.Fashion.Majorized x y ∧ RetailVariety.Fashion.Majorized y x

/-- Definition 3 (p. 7), on `ℝⁿ_{≥0}`: `f` is Schur-concave if `x ⪯ y` implies `f(x) ≥ f(y)` for
nonnegative `x, y`. -/
def SchurConcaveOn {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y, Nonneg x → Nonneg y → RetailVariety.Fashion.Majorized x y → f y ≤ f x

/-- Definition 3 (p. 7), on `ℝⁿ_{≥0}`: `g` is Schur-convex if `x ⪯ y` implies `g(x) ≤ g(y)` for
nonnegative `x, y`. -/
def SchurConvexOn {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y, Nonneg x → Nonneg y → RetailVariety.Fashion.Majorized x y → g x ≤ g y

/-- `f : ℝⁿ_{≥0} → ℝ_{≥0}`: `f` takes nonnegative values on nonnegative vectors. -/
def NonnegObjective {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x, Nonneg x → 0 ≤ f x

/-- Symmetric on `ℝⁿ_{≥0}`: invariant under every permutation of the coordinates. -/
def SymmetricOn {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) x, Nonneg x → f (x ∘ σ) = f x

/-- The nonnegative orthant `ℝⁿ_{≥0}` as a set. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {x | Nonneg x}

/-- `ℓ` is a majorization-minimal feasible load of `E` (Fact 2, p. 7): `ℓ ∈ Δ(E)` and
`ℓ ⪯ ℓ'` for every `ℓ' ∈ Δ(E)`. -/
def IsOPT {n m : ℕ} (E : Fin m → Request n) (ℓ : Fin n → ℝ) : Prop :=
  ℓ ∈ loadSet E ∧ ∀ ℓ' ∈ loadSet E, RetailVariety.Fashion.Majorized ℓ ℓ'

open Classical in
/-- `OPT(E)` (Fact 2, p. 7): the majorization-minimal feasible load (unique by Fact 2);
`0` if none exists (never the case for a sequence with non-empty neighbourhoods and nonnegative
quantities, by Fact 2). -/
noncomputable def OPT {n m : ℕ} (E : Fin m → Request n) : Fin n → ℝ :=
  if h : ∃ ℓ, IsOPT E ℓ then Classical.choose h else 0

/-- `x↑` (p. 4): the increasing rearrangement of `x` (its `i`-th entry is the `i`-th smallest
entry of `x`), via Mathlib's `Tuple.sort`. -/
noncomputable def sortAsc {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sort x

end WaterFillingMinimax


