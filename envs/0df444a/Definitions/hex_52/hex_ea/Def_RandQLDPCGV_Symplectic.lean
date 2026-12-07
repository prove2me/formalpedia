-- Prove2me | Definitions.hex_52.hex_ea.Def_RandQLDPCGV_Symplectic
-- name    : RandQLDPCGV_Symplectic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:30.289937+00:00
-- url     : https://prove2.me/theorems/52ead3ee-e3b4-5f86-b890-c90b45692eac
-- title:
--   The symplectic space $\mathbb F_p^{2N}$, weights $\mathrm{wt}_p,\mathrm{wt}_q$, $L^{\perp_{\rm sym}}$, code distance, check weight, counts $A_S,A_w,A_{<w}$, $\eta$-degeneracy
-- statement:
--   Let $p$ be a prime. A vector of $\mathbb F_p^{2N}$ is a family $v=(x_i,z_i)_{i\in\iota}$ of pairs in $\mathbb F_p\times\mathbb F_p$ indexed by a finite set $\iota$ of $N$ qudits. The **symplectic form** is
--   $$\langle (x,z),(x',z')\rangle_{\rm sym}=\langle x,z'\rangle-\langle z,x'\rangle .$$
--   For a subspace $L$, $L^{\perp_{\rm sym}}=\{v:\langle u,v\rangle_{\rm sym}=0\ \forall u\in L\}$, and $L$ is **isotropic** if $L\subseteq L^{\perp_{\rm sym}}$ (Definition 2.1). A linear map is **symplectic** if it preserves the form (Definition 2.3).
--
--   For $q=p^m$ the space $\mathbb F_p^{2mn}$ is the case $\iota=[n]\times[m]$: the $i$-th **block** $v_i=(x_i,z_i)\in\mathbb F_p^{2m}$ is the $i$-th $q$-ary coordinate. The **$p$-ary weight** $\mathrm{wt}_p(v)$ counts nonzero pairs; the **$q$-ary weight** $\mathrm{wt}_q(v)=|\mathrm{Supp}(v)|$ counts nonzero blocks. The **coset weight** is $\|v\|_L=\min_{y\in L}\mathrm{wt}(v+y)$.
--
--   An isotropic $L\le\mathbb F_p^{2mn}$ with $\dim L=m(n-k)$ is an $[[n,k,d]]_q$ **stabilizer code** with distance $d=\min\{\mathrm{wt}_q(v):v\in L^{\perp_{\rm sym}}\setminus L\}$ (Definition 2.2); it has **checks of weight at most $w$** if $L$ has a basis of vectors of weight at most $w$. The counts are $A_S(M)=|\{y\in M:\mathrm{Supp}(y)=S\}|$, $A_w(M)=|\{y\in M:\mathrm{wt}_q(y)=w\}|$ and $A_{<w}(M)$. For $1\le d_0\le d$ and $0\le\eta\le1$, $L$ is **$\eta$-degenerate below $d_0$** if $A_{<d_0}(L)\le|L|^\eta$ (Definition 3.4). Finally, $\Pr$ and $\mathbb E$ over a finite set are uniform.
--
--   These objects carry every statement of the mission.
--
--   **Formalization Note** Distances live in $\mathbb N\cup\{\infty\}$, with $d=\infty$ when $L^{\perp_{\rm sym}}=L$. "Distance at least $x$" (resp. "greater than $x$") for a real $x$ means every $v\in L^{\perp_{\rm sym}}\setminus L$ has weight $\ge x$ (resp. $>x$). $\dim L=m(n-k)$ is written $\dim L+mk=mn$. The uniform probability of an event over a finite set $S$ is $|\{x\in S:E(x)\}|/|S|$.
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Section 2.1, pp. 7–8 (PDF 9–10): Definitions 2.1, 2.2, 2.3, notation p. 8, A_S p. 10, Definition 3.4 p. 11

import Mathlib

/-!
# Symplectic space, weights, stabilizer-code parameters and weight counts

Mittal, Srivastava, Tulsiani, Wootters, *Random Quantum LDPC Codes Approaching the
Gilbert–Varshamov Bound*, arXiv:2610.02648v1, Section 2.1 (pp. 7–8, PDF 9–10): the symplectic
form, `wt_q`, `wt_p`, Definition 2.1 (isotropic subspaces, `L^{⊥sym}`), Definition 2.2 (code
parameters, distance, check weight), the coset weight `‖v‖_L`, the counts `A_w(M)`, `A_{<w}(M)`
(p. 8) and `A_S(M)` (p. 10), and Definition 3.4 (low-weight degeneracy, p. 11).

**Formalization Note.** A vector of `F_p^{2N}` indexed by a finite type `ι` of qudits is a map
`ι → F_p × F_p`, `v i = (x_i, z_i)`. The `p`-ary block form `F_p^{2mn}` of the paper is the case
`ι = κ × μ` with `κ` the `n` q-ary coordinates and `μ` the `m` positions inside a block, so that
`v (i, ℓ) = (x_{i,ℓ}, z_{i,ℓ})`. The `p`-ary weight `wt_p` is `wt` (number of nonzero pairs);
the `q`-ary weight `wt_q` is `wtBlk` (number of nonzero blocks). Distances take values in `ℕ∞`,
with `d = ⊤` when `L^{⊥sym} = L` (the minimum over an empty set). Counts are cardinalities.
-/

namespace RandQLDPCGV

open scoped BigOperators

/-- `F_p^{2|ι|}`: one pair `(x_i, z_i) ∈ F_p × F_p` per qudit `i ∈ ι`. -/
abbrev QV (p : ℕ) (ι : Type*) := ι → ZMod p × ZMod p

section Form

variable {p : ℕ} {ι : Type*} [Fintype ι]

/-- The standard symplectic form `⟨(x,z),(x',z')⟩_sym = ⟨x, z'⟩ − ⟨z, x'⟩` (p. 8), as a bilinear map. -/
def symp : QV p ι →ₗ[ZMod p] QV p ι →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) (fun v w => ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1))
    (fun v₁ v₂ w => by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c v w => by
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun v w₁ w₂ => by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c v w => by
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

/-- The symplectic complement `L^{⊥sym} = {v : ⟨u, v⟩_sym = 0 ∀ u ∈ L}` (Definition 2.1). -/
def sympPerp (L : Submodule (ZMod p) (QV p ι)) : Submodule (ZMod p) (QV p ι) :=
  L.orthogonalBilin symp

/-- `L` is isotropic: `L ⊆ L^{⊥sym}` (Definition 2.1). -/
def IsIsotropic (L : Submodule (ZMod p) (QV p ι)) : Prop := L ≤ sympPerp L

/-- A linear map is symplectic when it preserves the symplectic form (Definition 2.3). -/
def IsSymplectic {μ ν : Type*} [Fintype μ] [Fintype ν] (φ : QV p μ →ₗ[ZMod p] QV p ν) : Prop :=
  ∀ u v, symp (φ u) (φ v) = symp u v

end Form

section Weights

variable {p : ℕ} {ι : Type*} [Fintype ι]

/-- The weight of `v` over its qudit index set: the number of nonzero pairs `v i ≠ 0`.
For `ι = κ × μ` this is the `p`-ary weight `wt_p` (p. 8). -/
noncomputable def wt (v : QV p ι) : ℕ := by
  classical exact (Finset.univ.filter fun i => v i ≠ 0).card

/-- The `i`-th block `v_i = (x_i, z_i) ∈ F_p^{2m}` of a block vector (p. 8). -/
def block {κ μ : Type*} (v : QV p (κ × μ)) (i : κ) : QV p μ := fun ℓ => v (i, ℓ)

/-- The block support `Supp(v) = {i : v_i ≠ 0}` in the `q`-ary view (pp. 8, 10). -/
noncomputable def blockSupp {κ μ : Type*} [Fintype κ] (v : QV p (κ × μ)) : Finset κ := by
  classical exact Finset.univ.filter fun i => block v i ≠ 0

/-- The `q`-ary weight `wt_q(v) = |{i : (x_i, z_i) ≠ (0,0)}|`, `q = p^m` (p. 8). -/
noncomputable def wtBlk {κ μ : Type*} [Fintype κ] (v : QV p (κ × μ)) : ℕ := (blockSupp v).card

/-- The coset weight `‖v‖_L = min_{y ∈ L} wt(v + y)` for a weight function `w` (p. 8). -/
noncomputable def cosetWt (w : QV p ι → ℕ) (L : Submodule (ZMod p) (QV p ι)) (v : QV p ι) : ℕ :=
  ⨅ y : L, w (v + (y : QV p ι))

end Weights

section Code

variable {p : ℕ} {ι : Type*} [Fintype ι]

/-- The distance `d(L) = min {w(v) : v ∈ L^{⊥sym} \ L}` for a weight function `w`
(Definition 2.2), in `ℕ∞`; it is `⊤` when `L^{⊥sym} \ L = ∅`. -/
noncomputable def codeDist (w : QV p ι → ℕ) (L : Submodule (ZMod p) (QV p ι)) : ℕ∞ :=
  ⨅ v ∈ {v | v ∈ sympPerp L ∧ v ∉ L}, (w v : ℕ∞)

/-- "`L` has distance at least `x`" for a real `x`: every `v ∈ L^{⊥sym} \ L` has `w(v) ≥ x`. -/
def DistAtLeast (w : QV p ι → ℕ) (L : Submodule (ZMod p) (QV p ι)) (x : ℝ) : Prop :=
  ∀ v ∈ sympPerp L, v ∉ L → x ≤ (w v : ℝ)

/-- "`L` has distance greater than `x`": every `v ∈ L^{⊥sym} \ L` has `w(v) > x`. -/
def DistGreater (w : QV p ι → ℕ) (L : Submodule (ZMod p) (QV p ι)) (x : ℝ) : Prop :=
  ∀ v ∈ sympPerp L, v ∉ L → x < (w v : ℝ)

/-- The code has checks of weight at most `t` (Definition 2.2): `L` has an `F_p`-basis of
vectors each of weight at most `t` (for the weight function `w`). -/
def HasChecksOfWeight (w : QV p ι → ℕ) (L : Submodule (ZMod p) (QV p ι)) (t : ℕ) : Prop :=
  ∃ (r : ℕ) (b : Module.Basis (Fin r) (ZMod p) L), ∀ j, w (b j : QV p ι) ≤ t

/-- `L ⩽ F_p^{2mn}` (blocks `κ = Fin n`, `μ = Fin m`) defines an `[[n, k]]_{p^m}` stabilizer code
(Definition 2.2): `L` is isotropic and `dim_{F_p} L = m (n − k)`, written `dim L + m k = m n`. -/
def IsStabCode {κ μ : Type*} [Fintype κ] [Fintype μ] (L : Submodule (ZMod p) (QV p (κ × μ)))
    (k : ℕ) : Prop :=
  IsIsotropic L ∧ Module.finrank (ZMod p) L + Fintype.card μ * k =
    Fintype.card μ * Fintype.card κ

/-- `A_S(M) = |{y ∈ M : Supp(y) = S}|` (p. 10). -/
noncomputable def countSupp {κ μ : Type*} [Fintype κ] (M : Set (QV p (κ × μ))) (S : Finset κ) : ℕ :=
  {y | y ∈ M ∧ blockSupp y = S}.ncard

/-- `A_w(M) = |{y ∈ M : wt_q(y) = w}|` (p. 8). -/
noncomputable def countWt {κ μ : Type*} [Fintype κ] (M : Set (QV p (κ × μ))) (w : ℕ) : ℕ :=
  {y | y ∈ M ∧ wtBlk y = w}.ncard

/-- `A_{<w}(M) = |{y ∈ M : wt_q(y) < w}|` (p. 8). -/
noncomputable def countLt {κ μ : Type*} [Fintype κ] (M : Set (QV p (κ × μ))) (w : ℕ) : ℕ :=
  {y | y ∈ M ∧ wtBlk y < w}.ncard

/-- The nontrivial logical vectors `L^{⊥sym} \ L`, as a set. -/
def logicals (L : Submodule (ZMod p) (QV p ι)) : Set (QV p ι) :=
  {v | v ∈ sympPerp L ∧ v ∉ L}

/-- Definition 3.4 (low-weight degeneracy). For an integer `1 ≤ d₀ ≤ d(L)` (`q`-ary distance) and
`0 ≤ η ≤ 1`, the code `L` is `η`-degenerate below `d₀` if `A_{<d₀}(L) ≤ |L|^η` (the zero vector
is counted). -/
def IsDegenerateBelow {κ μ : Type*} [Fintype κ] [Fintype μ] (L : Submodule (ZMod p) (QV p (κ × μ)))
    (d₀ : ℕ) (η : ℝ) : Prop :=
  1 ≤ d₀ ∧ (d₀ : ℕ∞) ≤ codeDist wtBlk L ∧ 0 ≤ η ∧ η ≤ 1 ∧
    (countLt (L : Set (QV p (κ × μ))) d₀ : ℝ) ≤ (Nat.card L : ℝ) ^ η

end Code

/-- The uniform probability of the event `E` over a finite set `S`: `|{x ∈ S : E x}| / |S|`.
Every random model of the paper draws uniformly from a finite set. -/
noncomputable def unifProb {α : Type*} (S : Set α) (E : α → Prop) : ℝ :=
  ({x | x ∈ S ∧ E x}.ncard : ℝ) / (S.ncard : ℝ)

/-- The uniform average `E_{x ∈ S} f(x) = (∑_{x ∈ S} f x) / |S|` over a finite set `S`. -/
noncomputable def unifExp {α : Type*} (S : Set α) (f : α → ℝ) : ℝ :=
  (∑ᶠ x ∈ S, f x) / (S.ncard : ℝ)

end RandQLDPCGV


