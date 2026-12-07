-- Prove2me | Definitions.hex_96.hex_65.Def_LocalDecodersFT_Basic
-- name    : LocalDecodersFT_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:35.038486+00:00
-- url     : https://prove2.me/theorems/96652746-ab15-56ad-9405-4a93e5d1e0ca
-- title:
--   Periodic lattice $\mathbb Z_L^D$, $p$-bounded noise, clusters and the sparsity hierarchy
-- statement:
--   Let $\Lambda=\mathbb Z_L^D$ be the periodic $D$-dimensional lattice. Distances are $\ell^1$ distances taken the short way around each circle, $d(x,y)=\sum_i \min(|x_i-y_i|,L-|x_i-y_i|)$, and $B_r(x)=\{y: d(x,y)\le r\}$ is the closed ball.
--
--   **$p$-bounded noise** (Definition 2.1). A noise realization is a random subset $N$ of a set of fault locations. Its law is $p$-bounded if for every finite set $A$ of locations
--   $$\mathbb P[A\subseteq N]\le p^{|A|}.$$
--
--   **Clusters** (Definition 2.2). For a noise realization $N$ and a distance $d$, a $(W,B)$-cluster is a nonempty subset $C\subseteq N$ with $\operatorname{diam}(C)\le W$ that is separated from every other error of $N$ by a distance greater than $B$.
--
--   **Sparsity hierarchy** (inequalities (2.2), Definition 2.3). Fix positive $\beta,\gamma$ and an integer $n\ge1$ with
--   $$\frac{2\gamma}{1-1/n}<\beta<\gamma n,$$
--   and set $w_k=2\beta n^k$, $b_k=(\gamma n-\beta)n^k$. Put $N_0=N$, and obtain $N_{k+1}$ from $N_k$ by deleting all $(w_k,b_k)$-clustered errors of $N_k$. The $k$-clusters of $N$ are the $(w_k,b_k)$-clusters of $N_k$, and $E_k=N_k\setminus N_{k+1}$.
--
--   These objects organise every probabilistic statement of the mission.
--
--   **Formalization Note** A noise realization is encoded as its indicator $\omega:\alpha\to\{\mathrm{true},\mathrm{false}\}$, and its law is a probability measure on these indicators. The left inequality of (2.2) is stored multiplied out, as $2\gamma<\beta(1-1/n)$; this excludes $n=1$, where the paper's left-hand side is $+\infty$. For $L=0$ the type `Site D 0` is $\mathbb Z^D$.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Section 2.1 p. 18-19; Definitions 2.1-2.3 and inequalities (2.2), pp. 21-22

import Mathlib

/-!
Basic objects for Selub, Bhardwaj and Lake, *Local decoders for fault-tolerant quantum
computation and translation-invariant stabilizer codes* (arXiv:2609.11457v2), Sections 2.1-2.2,
pp. 18-22.

* the periodic lattice `Λ = ℤ_L^D` with the `ℓ¹` (torus) distance and closed balls;
* `p`-bounded noise (Definition 2.1) on an arbitrary set of fault locations;
* clusters, the level-`k` noise sets `N_k` and `k`-clusters (Definitions 2.2-2.3);
* the sparsity parameters `(β, γ, n)` of inequalities (2.2) and the scales `w_k`, `b_k`.
-/

open MeasureTheory

namespace LocalDecodersFT

/-! ### The periodic lattice -/

/-- A site of the periodic `D`-dimensional lattice `Λ = ℤ_L^D` (p. 18). For `L = 0` this is
`ℤ^D`. -/
abbrev Site (D L : ℕ) := Fin D → ZMod L

/-- The `ℓ¹` norm `‖n‖₁` of a displacement vector `n ∈ ℤ^D` (p. 19). -/
def l1norm {D : ℕ} (n : Fin D → ℤ) : ℕ := ∑ i, (n i).natAbs

/-- The `ℓ¹` distance on the periodic lattice `ℤ_L^D` (p. 19): in each coordinate the shorter
way around the circle `ℤ_L`. -/
def tdist {D L : ℕ} (x y : Site D L) : ℕ := ∑ i, ((x i - y i).valMinAbs).natAbs

/-- The closed ball `B_r(x) = {y ∈ Λ : d(x, y) ≤ r}` (p. 19); the radius is real because the
paper's radii (`a r`, `λ w_k`, ...) are real multiples. -/
def ball {D L : ℕ} (x : Site D L) (r : ℝ) : Set (Site D L) := {y | (tdist x y : ℝ) ≤ r}

/-- Translation of a site by a displacement `n ∈ ℤ^D`, modulo `L`. -/
def shift {D L : ℕ} (x : Site D L) (n : Fin D → ℤ) : Site D L := fun i => x i + (n i : ZMod L)

/-! ### `p`-bounded noise (Definition 2.1) -/

/-- **`p`-bounded noise** (Definition 2.1, p. 21). A noise realization is a random subset of the
set `α` of fault locations, encoded as its indicator `ω : α → Bool`; its law is a probability
measure `μ`. The noise is `p`-bounded if for every finite set `A` of locations
`P[A ⊆ N] ≤ p^{|A|}`. -/
def IsPBounded {α : Type*} (μ : Measure (α → Bool)) (p : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ A : Finset α, μ {ω | ∀ a ∈ A, ω a = true} ≤ ENNReal.ofReal (p ^ A.card)

/-! ### Clustering (Definitions 2.2-2.3) -/

section Clustering

variable {α : Type*} [DecidableEq α]

/-- The diameter `diam(S) = max_{u,v ∈ S} d(u, v)` of a finite set of locations for a
distance `d` (p. 21); `0` for the empty set. -/
def diam (d : α → α → ℕ) (S : Finset α) : ℕ := S.sup fun u => S.sup fun v => d u v

/-- A **`(W, B)`-cluster** of the noise realization `N` (Definition 2.2, p. 21): a nonempty
subset `C ⊆ N` of diameter at most `W` that is separated from all other errors of `N` by a
distance greater than `B`. -/
def IsCluster (d : α → α → ℕ) (N C : Finset α) (W B : ℝ) : Prop :=
  C.Nonempty ∧ C ⊆ N ∧ (diam d C : ℝ) ≤ W ∧ ∀ u ∈ N \ C, ∀ v ∈ C, B < (d u v : ℝ)

/-- An error `x ∈ N` is `(W, B)`-clustered if it belongs to some `(W, B)`-cluster of `N`
(Definition 2.2). -/
def IsClustered (d : α → α → ℕ) (N : Finset α) (W B : ℝ) (x : α) : Prop :=
  ∃ C, IsCluster d N C W B ∧ x ∈ C

/-- The **sparsity parameters** `(β, γ, n)`: positive reals `β, γ` and a positive integer `n`
with `2γ / (1 − 1/n) < β < γ n` (inequalities (2.2), p. 21). The left inequality is written
multiplied out, `2γ < β (1 − 1/n)`, so that `n = 1` (where the paper's left side is `+∞`) is
excluded rather than read through Lean's `x / 0 = 0`. -/
def SparsityParams (β γ : ℝ) (n : ℕ) : Prop :=
  0 < β ∧ 0 < γ ∧ 0 < n ∧ 2 * γ < β * (1 - 1 / (n : ℝ)) ∧ β < γ * n

/-- The cluster diameter scale `w_k = w_0 n^k`, `w_0 = 2β` (p. 21). -/
def wScale (β : ℝ) (n k : ℕ) : ℝ := 2 * β * (n : ℝ) ^ k

/-- The buffer scale `b_k = b_0 n^k`, `b_0 = γ n − β` (p. 21). -/
def bScale (β γ : ℝ) (n k : ℕ) : ℝ := (γ * n - β) * (n : ℝ) ^ k

open Classical in
/-- The level-`k` noise set `N_k` (Definition 2.3, p. 22): `N_0 = N`, and `N_{k+1}` is `N_k`
with all its `(w_k, b_k)`-clustered errors deleted. -/
noncomputable def levelSet (d : α → α → ℕ) (β γ : ℝ) (n : ℕ) (N : Finset α) : ℕ → Finset α
  | 0 => N
  | k + 1 =>
    (levelSet d β γ n N k).filter fun x =>
      ¬ IsClustered d (levelSet d β γ n N k) (wScale β n k) (bScale β γ n k) x

/-- The level-`k` clustered error set `E_k = N_k ∖ N_{k+1}` (Definition 2.3). -/
noncomputable def levelErrors (d : α → α → ℕ) (β γ : ℝ) (n : ℕ) (N : Finset α) (k : ℕ) :
    Finset α :=
  levelSet d β γ n N k \ levelSet d β γ n N (k + 1)

open Classical in
/-- The **`k`-clusters** of `N` (Definition 2.3): the `(w_k, b_k)`-clusters of the level-`k`
noise set `N_k`. -/
noncomputable def kClusters (d : α → α → ℕ) (β γ : ℝ) (n : ℕ) (N : Finset α) (k : ℕ) :
    Finset (Finset α) :=
  (levelSet d β γ n N k).powerset.filter fun C =>
    IsCluster d (levelSet d β γ n N k) C (wScale β n k) (bScale β γ n k)

end Clustering

/-- The set of locations where a noise realization `ω : α → Bool` has a fault, as a finite
set. -/
def faultSet {α : Type*} [Fintype α] (ω : α → Bool) : Finset α :=
  Finset.univ.filter fun a => ω a = true

end LocalDecodersFT


