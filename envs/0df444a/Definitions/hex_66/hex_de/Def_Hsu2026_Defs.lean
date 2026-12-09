-- Prove2me | Definitions.hex_66.hex_de.Def_Hsu2026_Defs
-- name    : Hsu2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:18:42.320426+00:00
-- url     : https://prove2.me/theorems/66de6150-2a33-5695-a8ae-c05667d9bc0f
-- title:
--   Definitions: nonlinear Markov chains, consequent sets, cross-Sarymsakov families
-- statement:
--   Stochastic matrices, probability rows, one-stage consequent sets F_A(I), Sarymsakov and cross-Sarymsakov families (Definition 1), common mass o(p,q), the l1 norm, the row distance d_r, the distribution map T(mu) = mu P_mu, the L-step nonlinear product Q^(L)_mu, the sharpness matrix S, and the matrices of Examples 1 to 3 and Section III-D.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Sections II to IV

import Mathlib

/-!
# Definitions for Hsu (2026), *Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains*

Source: Shun-Pin Hsu, arXiv:2612.09423v1 (2026), Sections II to IV.

States are `Fin n` (the paper's `N = {1, …, n}`, shifted to `0, …, n-1`). Distributions are
probability rows `μ : Fin n → ℝ` (2), transition matrices are real `n × n` matrices, and a
nonlinear Markov chain is a map `P` from distributions to matrices, with the distribution map
`T μ = μ P_μ` (1). Products of matrices are ordered from left to right in time (4).
-/

namespace Hsu2026

open Matrix

/-- Real square matrices indexed by the `n` states. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

/-- A stochastic matrix (the set `S_n`): nonnegative with every row summing to one. -/
def IsStochastic (A : Mat n) : Prop := (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

/-- A probability row (2): nonnegative entries summing to one. -/
def IsProbRow (μ : Fin n → ℝ) : Prop := (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1

open Classical in
/-- One-stage consequent indices `F_A(I) = {j : a_ij > 0 for some i ∈ I}` (6). -/
noncomputable def consequent (A : Mat n) (I : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∃ i ∈ I, 0 < A i j

/-- A scrambling matrix: stochastic, and every two rows have a common positive column. -/
def IsScrambling (A : Mat n) : Prop := IsStochastic A ∧ ∀ i j, ∃ l, 0 < A i l ∧ 0 < A j l

/-- A Sarymsakov matrix [10]: stochastic, and for any disjoint nonempty `I, J` either the
consequent sets intersect or `|F_A(I) ∪ F_A(J)| > |I ∪ J|`. -/
def IsSarymsakov (A : Mat n) : Prop :=
  IsStochastic A ∧ ∀ I J : Finset (Fin n), I.Nonempty → J.Nonempty → Disjoint I J →
    (consequent A I ∩ consequent A J).Nonempty ∨
      (I ∪ J).card < (consequent A I ∪ consequent A J).card

/-- Cross-Sarymsakov family (Definition 1): a nonempty family of stochastic matrices such that
every ordered pair `A, B` satisfies (7) and, for disjoint nonempty `I, J`, (8) or (9). -/
def IsCrossSarymsakov (K : Set (Mat n)) : Prop :=
  K.Nonempty ∧ (∀ A ∈ K, IsStochastic A) ∧
    ∀ A ∈ K, ∀ B ∈ K,
      (∀ i, (consequent A {i} ∩ consequent B {i}).Nonempty) ∧
      ∀ I J : Finset (Fin n), I.Nonempty → J.Nonempty → Disjoint I J →
        (consequent A I ∩ consequent B J).Nonempty ∨
          (I ∪ J).card < (consequent A I ∪ consequent B J).card

/-- Common mass `o(p, q) = ∑_j min{p_j, q_j}` (10). -/
def overlap (p q : Fin n → ℝ) : ℝ := ∑ j, min (p j) (q j)

/-- The `ℓ¹` norm `‖v‖₁ = ∑_i |v_i|`. -/
def l1norm (v : Fin n → ℝ) : ℝ := ∑ i, |v i|

/-- Row distance `d_r(A, B) = max_i ‖e_iᵀ (A - B)‖₁` (11). -/
noncomputable def rowDist (A B : Mat n) : ℝ := ⨆ i, l1norm (A i - B i)

/-- The distribution map `T(μ) = μ P_μ` of the nonlinear chain (1). -/
def chainMap (P : (Fin n → ℝ) → Mat n) (μ : Fin n → ℝ) : Fin n → ℝ := vecMul μ (P μ)

/-- The `L`-step product `Q^{(L)}_μ = P_{μ(0)} P_{μ(1)} ⋯ P_{μ(L-1)}` with `μ(t) = T^t(μ)` (4). -/
def prodSeq (P : (Fin n → ℝ) → Mat n) (L : ℕ) (μ : Fin n → ℝ) : Mat n :=
  (List.ofFn fun t : Fin L => P ((chainMap P)^[t] μ)).prod

/-- The sharpness matrix of Section III-D: `S₁₁ = 1` and `S_{i,i-1} = S_{ii} = 1/2` for
`2 ≤ i ≤ n` (states shifted to `0, …, n-1`), all other entries zero. -/
noncomputable def sharpMatrix (n : ℕ) : Mat n := fun i j =>
  if i.val = 0 then (if j.val = 0 then 1 else 0)
  else if j = i ∨ j.val + 1 = i.val then 1 / 2 else 0

/-- Example 1, the three-zone routing matrix `P(u)` (35). -/
noncomputable def ex1Mat (u : ℝ) : Mat 3 :=
  !![(1 + u) / 4, (1 + u) / 4, (1 - u) / 2;
     (1 - u) / 4, (1 - u) / 4, (1 + u) / 2;
     1 / 4, 1 / 4, 1 / 2]

/-- Example 1: the chain `P_μ = P(√μ₃)`. -/
noncomputable def ex1Chain (μ : Fin 3 → ℝ) : Mat 3 := ex1Mat (Real.sqrt (μ 2))

/-- Example 1: the desired distribution `π_d = [1/4, 1/4, 1/2]`. -/
noncomputable def ex1Target : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

/-- Example 2, the swarm routing kernel (41)-(42) on four regions of a directed ring:
`u_i = γ [μ_i - μ_{i+2}]⁺` (indices modulo four). -/
noncomputable def ex2Chain (γ : ℝ) (μ : Fin 4 → ℝ) : Mat 4 :=
  let u : Fin 4 → ℝ := fun i => γ * max (μ i - μ (i + 2)) 0
  !![1 / 2 - u 0, 1 / 2, u 0, 0;
     0, 1 / 2 - u 1, 1 / 2, u 1;
     u 2, 0, 1 / 2 - u 2, 1 / 2;
     1 / 2, u 3, 0, 1 / 2 - u 3]

/-- Example 3, the routing matrix `P(u)` (46) with `β = 1/10` and `a = 1 - β`. -/
noncomputable def ex3Mat (u : ℝ) : Mat 3 :=
  !![0, 1, 0;
     9 / 10, u / 10, (1 - u) / 10;
     9 / 10, 1 / 10, 0]

/-- Example 3: the chain `P_μ = P(φ(μ))` with polynomial routing input `φ(μ) = z(1 - y)` for
`μ = [x, y, z]`. -/
noncomputable def ex3Chain (μ : Fin 3 → ℝ) : Mat 3 := ex3Mat (μ 2 * (1 - μ 1))

/-- Section III-D example: `f(x) = x - (x - 1/4)(x - 1/2)(x - 3/4)`. -/
noncomputable def secDf (x : ℝ) : ℝ := x - (x - 1 / 4) * (x - 1 / 2) * (x - 3 / 4)

/-- Section III-D chain on two states: both rows of `P_μ` equal `[f(μ₁), 1 - f(μ₁)]`. -/
noncomputable def secDChain (μ : Fin 2 → ℝ) : Mat 2 :=
  fun _ j => ![secDf (μ 0), 1 - secDf (μ 0)] j

/-- Section III-D equality case: both rows of `P_μ` equal `[g(μ₁), 1 - g(μ₁)]` with
`g(x) = (1 + x²)/3`. -/
noncomputable def secDEqChain (μ : Fin 2 → ℝ) : Mat 2 :=
  fun _ j => ![(1 + μ 0 ^ 2) / 3, 1 - (1 + μ 0 ^ 2) / 3] j

end Hsu2026


