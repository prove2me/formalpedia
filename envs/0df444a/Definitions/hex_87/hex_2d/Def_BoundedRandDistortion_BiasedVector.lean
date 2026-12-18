-- Prove2me | Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector
-- name    : BoundedRandDistortion_BiasedVector
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:44.804186+00:00
-- url     : https://prove2.me/theorems/872de17a-ee09-57a6-9f6c-6fd746f1403e
-- title:
--   Biased metrics and the functions $\ell(D,t)$, $r(t)$, $L(D)$, $R$
-- statement:
--   A biased vector is $x\in\mathbb R^m_{\ge0}$ with $x_{i^*}=0$ for a distinguished candidate $i^*$. The biased metric it induces has $d(i^*,v)=\frac12\max_{i\succeq_v j}(x_i-x_j)$ and $d(j,v)=d(i^*,v)+\min_{k:\,j\succeq_v k}x_k$ (Definition 2.5); $\mathrm{SC}(j)=\frac1n\sum_v d(j,v)$. With $I_t=\{k:x_k\le t\}$: $\ell(D,t)=\sum_{j\notin I_t}s_{I_t\succ j}\,p_j$, $r(t)=1-s_{\forall i\succ j,\,x_i-x_j\le t}$, $L(D)=\int_0^\infty\ell(D,t)\,dt$ and $R=\int_0^\infty r(t)\,dt$ (both integrands are bounded step functions vanishing for $t\ge\max_k x_k$, so the integrals are finite). A lottery has distortion at most $c$ on one biased metric if $\sum_j D(j)\mathrm{SC}(j)\le c\,\mathrm{SC}(i^*)$.
-- source:
--   arXiv:2602.08871v2, Definition 2.5 and Section 2.3, PDF p. 9-10

import Definitions.hex_7c.hex_6e.Def_BoundedRandDistortion_Election

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Definition 2.5 (PDF p. 9): the data of a biased metric, a nonnegative vector
`(x_1, …, x_m)` with `x_{i*} = 0` for a distinguished candidate `i*`. -/
structure BiasedVector (C : Type*) where
  x : C → ℝ
  istar : C
  nonneg : ∀ k, 0 ≤ x k
  zero_at : x istar = 0

variable {V C : Type*} [Fintype V] [Fintype C]

/-- The weak preference `a ⪰_v b` (`a = b` or `a ≻_v b`). -/
def weakPref (E : Election V C) (v : V) (a b : C) : Prop :=
  a = b ∨ E.prefers v a b

/-- `d(i*, v) = ½ · max_{i ⪰_v j} (x_i − x_j)` (Definition 2.5). -/
def dStar (E : Election V C) (B : BiasedVector C) (v : V) : ℝ :=
  (1 / 2) * (Finset.univ.filter fun p : C × C => weakPref E v p.1 p.2).sup'
    ⟨(B.istar, B.istar), Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩⟩ (fun p => B.x p.1 - B.x p.2)

/-- `min_{k : j ⪰_v k} x_k`, which Definition 2.5 sets equal to `d(j,v) − d(i*,v)`. -/
def minBelow (E : Election V C) (B : BiasedVector C) (j : C) (v : V) : ℝ :=
  (Finset.univ.filter fun k => weakPref E v j k).inf' ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩⟩ B.x

/-- The biased voter–candidate distance `d(j, v) = d(i*, v) + min_{k : j ⪰_v k} x_k`
(for `j = i*` the minimum is `x_{i*} = 0`, so this agrees with `d(i*, v)`). -/
def dB (E : Election V C) (B : BiasedVector C) (j : C) (v : V) : ℝ :=
  dStar E B v + minBelow E B j v

/-- Social cost `SC(j) = (1/n) ∑_v d(j, v)` under the biased metric. -/
def scB (E : Election V C) (B : BiasedVector C) (j : C) : ℝ :=
  (∑ v, dB E B j v) / (Fintype.card V : ℝ)

/-- `I_t = {k ∈ C : x_k ≤ t}` (PDF p. 10). -/
def lowerSet (B : BiasedVector C) (t : ℝ) : Finset C :=
  Finset.univ.filter fun k => B.x k ≤ t

/-- `ℓ(D, t) = ∑_{j ∉ I_t} s_{I_t ≻ j} p_j` (Theorem 2.8, PDF p. 10). -/
def ell (E : Election V C) (B : BiasedVector C) (D : C → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ lowerSet B t), sSetCand E (lowerSet B t) j * D j

/-- `r(t) = 1 − s_{∀ i ≻ j, x_i − x_j ≤ t}` (Theorem 2.8, PDF p. 10). -/
def rFun (E : Election V C) (B : BiasedVector C) (t : ℝ) : ℝ :=
  1 - voterFrac V (fun v => ∀ i j, E.prefers v i j → B.x i - B.x j ≤ t)

/-- `L(D) = ∫_0^∞ ℓ(D, t) dt`. The integrand is a bounded step function vanishing for
`t ≥ max_k x_k`, hence integrable. -/
def Lint (E : Election V C) (B : BiasedVector C) (D : C → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), ell E B D t

/-- `R = ∫_0^∞ r(t) dt`. With `n ≥ 1` the integrand is a bounded step function vanishing for
`t ≥ max_k x_k`, hence integrable. -/
def Rint (E : Election V C) (B : BiasedVector C) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), rFun E B t

/-- Distortion of the lottery `D` on one fixed biased metric (Lemmas 7.3, 7.5):
`∑_j D(j) SC(j) ≤ c · SC(i*)`. -/
def BiasedDistortionAtMost (E : Election V C) (B : BiasedVector C) (D : C → ℝ) (c : ℝ) :
    Prop :=
  ∑ j, D j * scB E B j ≤ c * scB E B B.istar

end BoundedRandDistortion


