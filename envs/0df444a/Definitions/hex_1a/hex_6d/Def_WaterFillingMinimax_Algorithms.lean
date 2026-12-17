-- Prove2me | Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms
-- name    : WaterFillingMinimax_Algorithms
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:08.693481+00:00
-- url     : https://prove2.me/theorems/1a6dcd43-b55e-5eb7-808e-d710e31ef0ce
-- title:
--   Definitions 5-7, Algorithm 1 (pruning, height order, nestification), Algorithm 2 (repaired), the harmonic matrix $H$, Algorithm 3 and $I_{n,q}$
-- statement:
--   1. (Definition 6, Step 1) Edge $(i,t)$ is **active** if water-filling on $E$ gives $x_t(i)>0$. $E^{(1)}$ deletes the inactive edges: $N^{(1)}_t=\{i\in N_t:x_t(i)\neq0\}$, $q^{(1)}_t=q_t$.
--   2. (Definition 7) The **height** of online node $t$ is $h_t=\ell_t(i)$ for an $i$ in the support of $x_t$.
--   3. (Step 2) $\sigma$ is the unique permutation with $h_t<h_s\Rightarrow\sigma(t)<\sigma(s)$ and $h_t=h_s,\,t<s\Rightarrow\sigma(s)<\sigma(t)$, computed from the heights of $E^{(1)}$. Then $E^{(2)}_u=E^{(1)}_{\sigma^{-1}(u)}$.
--   4. (Definition 5, Step 3) The induced nested sequence of $E$ is $\hat N_t=\{i:t\le\mu_i\}$, $\hat q_t=q_t$. Algorithm 1 returns $\tilde E=E^{(3)}$, the induced nested sequence of $E^{(2)}$.
--   5. (Algorithm 2, repaired) On a nested $\tilde E$ with $\tilde\mu_i$ and $\varphi_t=|\{i:\tilde\mu_i=t\}|$, start with $S_1=\{i:\tilde\mu_i\ge1\}$ (printed: $[n]$). Each round plays $N'_t=S_t$, $q'_t=\tilde q_t$, then removes from $S_t$ the $\varphi_t$ nodes with the smallest expected load $\mathbb E[\ell^{\mathcal A}_t]$ (ties arbitrary). `IsAlg2Output` says that $E'$ is one of its outputs.
--   6. $H(i,j)=\mathbf 1\{i\ge j\}/(n-j+1)$. Observation 3's vector is $z(i)=\sum_{t\in\Gamma_i\setminus\Gamma_{i-1}}q_t$.
--   7. (Algorithm 3) $N'_t=\{t,\dots,n\}$, $q'_t=\mathrm{OPT}(\tilde E)^{\uparrow}(t)$; `upperTri w` is the complete upper-triangular sequence with quantities $w$.
--   8. $I_{n,q}$ is the set of positive nondecreasing vectors with total $q$.
--
--   **Formalization Note** Indices are 0-based, so $H$ reads $\mathbf 1\{j\le i\}/(n-j)$. $\sigma^{-1}$ is the sorted list of online nodes in the Step 2 order. Algorithm 2 is a relation, which covers every tie-breaking. Its $S_1$ repair is explained in the Lemma 2 item.
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, p. 12 (Definitions 5-7), p. 13 (Algorithm 1), p. 18 (Algorithm 2), p. 19 (H, Algorithm 3), p. 20 (Observation 3's z), p. 30 (I_{n,q})

import Mathlib
import Definitions.hex_e1.hex_9f.Def_WaterFillingMinimax_Regret

/-!
# Algorithms 1-3: pruning, height order, nestification, policy deviation, worst-case sequences

Banerjee, Deo-Campo Vuong and Kleinberg, *Water-Filling is Universally Minimax Optimal*,
arXiv:2603.26893v1: Definitions 5-7 (p. 12), Algorithm 1 (p. 13), Algorithm 2 (p. 18),
Section 6 (p. 19, the harmonic matrix `H`, Algorithm 3), Observation 3 (p. 20, the vector `z`),
Appendix B.2 (p. 30, `I_{n,q}`).

* Online nodes are 0-based (`Fin m`); `lastNbr E i` is the 1-based `μ_i` (`0` if `i` has no
  neighbour), so the paper's `t ≤ μ_i` for the 1-based node `t` reads `t.val < lastNbr E i`.
* Definition 6: edge `(i, t)` is active iff `x_t(i) > 0` under water-filling; Step 1 of
  Algorithm 1 deletes the inactive edges `I_t = {i ∈ N_t | x_t(i) = 0}` (`pruneSeq`).
* Definition 7: the height `h_t = Σ_{s ≤ t} x_s(i) = ℓ_t(i)` for an `i` in the support of `x_t`
  (chosen; Observation 1's equalized loads make it independent of the choice); `0` if the support
  is empty (never for a playable node).
* Step 2: the order `t ≺ s` iff `h_t < h_s`, or `h_t = h_s` and `s < t` (ties reverse the arrival
  order) is a strict total order; `σ(t)` is the rank of `t` in it, and `heightOrderInv E u = σ⁻¹(u)`
  is the `u`-th node of the sorted list. `E^{(2)}_u = E^{(1)}_{σ⁻¹(u)}`.
* Definition 5: the induced nested sequence `N̂_t = {i | t ≤ μ_i}`, `q̂_t = q_t` (for every `E`).
* Algorithm 2 (with the boundary repair `S_1 = Ñ_1 = {i | μ̃_i ≥ 1}`, see the Lemma 2 item) is the
  relation `IsAlg2Output μ A Ẽ E'`: `E'` is one of its outputs for some admissible tie-breaking.
* `H(i, j) = 1{i ≥ j} / (n - j + 1)` (1-based); with 0-based `i, j : Fin n` this is
  `1{j ≤ i} / (n - j)`.
* Algorithm 3: `N'_t = {t, …, n}`, `q'_t = OPT(Ẽ)↑(t)` (`upperTri`, `alg3`).
-/

namespace WaterFillingMinimax

open Finset

/-- Step 1 of Algorithm 1 (Definition 6): delete the inactive edges, i.e. keep in `N_t` only the
offline nodes `i` with `x_t(i) ≠ 0` under water-filling on `E`; quantities unchanged. -/
noncomputable def pruneSeq {n m : ℕ} (E : Fin m → Request n) : Fin m → Request n :=
  fun t => ⟨(E t).N.filter (fun i => wfAlloc E t i ≠ 0), (E t).q⟩

open Classical in
/-- Definition 7 (p. 12): the height `h_t = ℓ_t(i)` of online node `t` under water-filling, for an
offline node `i` in the support of `x_t` (`0` if the support is empty). -/
noncomputable def height {n m : ℕ} (E : Fin m → Request n) (t : Fin m) : ℝ :=
  if h : ∃ i, 0 < wfAlloc E t i then loadAt wfPolicy E (t.val + 1) (Classical.choose h) else 0

/-- The Step 2 order: `a` precedes `b` iff `h_a < h_b`, or `h_a = h_b` and `b < a`. -/
def HeightBefore {n m : ℕ} (E : Fin m → Request n) (a b : Fin m) : Prop :=
  height E a < height E b ∨ (height E a = height E b ∧ b < a)

open Classical in
/-- `σ⁻¹` of Step 2 of Algorithm 1: `heightOrderInv E u` is the `u`-th online node of `E`
(0-based) in the order `HeightBefore E`, i.e. the unique `σ` with `h_t < h_s ⇒ σ(t) < σ(s)` and
`h_t = h_s, t < s ⇒ σ(s) < σ(t)`, inverted. -/
noncomputable def heightOrderInv {n m : ℕ} (E : Fin m → Request n) : Fin m → Fin m :=
  fun u =>
    ((List.finRange m).mergeSort (fun a b => decide (HeightBefore E a b ∨ a = b)))[u.val]'(by
      simp [List.length_mergeSort])

/-- Reorder online nodes: `(permuteSeq E τ)_u = E_{τ(u)}`. -/
def permuteSeq {n m : ℕ} (E : Fin m → Request n) (τ : Fin m → Fin m) : Fin m → Request n :=
  fun u => E (τ u)

/-- Definition 5 (p. 12): the nested sequence induced by `E`: `N̂_t = {i | t ≤ μ_i}` (1-based `t`),
`q̂_t = q_t`. -/
def inducedNested {n m : ℕ} (E : Fin m → Request n) : Fin m → Request n :=
  fun t => ⟨univ.filter (fun i => t.val < lastNbr E i), (E t).q⟩

/-- `E^{(1)}` of Algorithm 1 (Step 1). -/
noncomputable def alg1Step1 {n m : ℕ} (E : Fin m → Request n) : Fin m → Request n :=
  pruneSeq E

/-- `E^{(2)}` of Algorithm 1 (Step 2): `E^{(1)}` reordered by the height order of `E^{(1)}`. -/
noncomputable def alg1Step2 {n m : ℕ} (E : Fin m → Request n) : Fin m → Request n :=
  permuteSeq (alg1Step1 E) (heightOrderInv (alg1Step1 E))

/-- `σ⁻¹` used in Step 2 of Algorithm 1 on input `E`. -/
noncomputable def alg1SigmaInv {n m : ℕ} (E : Fin m → Request n) : Fin m → Fin m :=
  heightOrderInv (alg1Step1 E)

/-- Algorithm 1 (p. 13): `Ẽ = E^{(3)}`, the nested sequence induced by `E^{(2)}`. -/
noncomputable def alg1 {n m : ℕ} (E : Fin m → Request n) : Fin m → Request n :=
  inducedNested (alg1Step2 E)

/-- `φ_t = |{i | μ̃_i = t}|` (Algorithm 2, p. 18), for the 1-based `t`. -/
def phi {n m : ℕ} (E : Fin m → Request n) (t : ℕ) : ℕ :=
  (univ.filter (fun i => lastNbr E i = t)).card

/-- Algorithm 2 (p. 18), with the boundary repair `S_1 = {i | μ̃_i ≥ 1}` (printed `S_1 = [n]`):
`E'` is an output of Algorithm 2 on the nested sequence `Ẽ` and the randomized policy `(μ, A)`.
`S k` is the paper's `S_{k+1}`. For each round `t` (0-based) `N'_t = S_t`, `q'_t = q̃_t`, and
`S_{t+1}` is `S_t` minus `φ_{t+1}` of its nodes with the smallest expected load `E[ℓ^A_{t+1}]` of
`A` on `E'` after round `t` (ties arbitrary: every removed node's expected load is at most every
kept node's). The expected load after round `t` only depends on `N'_0, …, N'_t`, so this is the
algorithm's sequential definition. -/
def IsAlg2Output {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A : Ω → PolicyFn n) (Et E' : Fin m → Request n) : Prop :=
  ∃ S : ℕ → Finset (Fin n),
    S 0 = univ.filter (fun i => 0 < lastNbr Et i) ∧
    (∀ t : Fin m, E' t = ⟨S t.val, (Et t).q⟩) ∧
    ∀ t : Fin m,
      S (t.val + 1) ⊆ S t.val ∧
      (S t.val \ S (t.val + 1)).card = phi Et (t.val + 1) ∧
      ∀ i ∈ S t.val \ S (t.val + 1), ∀ j ∈ S (t.val + 1),
        expLoadAt μ A E' (t.val + 1) i ≤ expLoadAt μ A E' (t.val + 1) j

/-- The harmonic matrix `H(i, j) = 1{i ≥ j} / (n - j + 1)` (p. 11, p. 19), 0-based:
`H i j = 1{j ≤ i} / (n - j)`. -/
noncomputable def harmonicMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then 1 / ((n : ℝ) - (j.val : ℝ)) else 0

/-- `Γ_{i-1}(E)` with `Γ_0(E) = ∅` (Observation 3), for the 0-based offline node `i`. -/
def prevGamma {n m : ℕ} (E : Fin m → Request n) (i : Fin n) : Finset (Fin m) :=
  if h : 0 < i.val then Gamma E ⟨i.val - 1, by omega⟩ else ∅

/-- The vector `z` of Observation 3 (p. 20): `z(i) = Σ_{t ∈ Γ_i(E) \ Γ_{i-1}(E)} q_t`. -/
def zVec {n m : ℕ} (E : Fin m → Request n) : Fin n → ℝ :=
  fun i => ∑ t ∈ Gamma E i \ prevGamma E i, (E t).q

/-- The complete upper-triangular sequence with quantities `w`: `n` online nodes,
`N_t = {t, …, n} = [n] \ [t-1]` and `q_t = w(t)` (Algorithm 3, Observation 6). -/
def upperTri {n : ℕ} (w : Fin n → ℝ) : Fin n → Request n :=
  fun t => ⟨univ.filter (fun i => t ≤ i), w t⟩

/-- Algorithm 3 (p. 19): `N'_t = {t, …, n}`, `q'_t = OPT(Ẽ)↑(t)`. -/
noncomputable def alg3 {n m : ℕ} (Et : Fin m → Request n) : Fin n → Request n :=
  upperTri (sortAsc (OPT Et))

/-- `I_{n,q}` (Appendix B.2, p. 30): positive vectors with total `q` and nondecreasing entries. -/
def Inq (n : ℕ) (q : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = q ∧ Monotone x}

end WaterFillingMinimax


