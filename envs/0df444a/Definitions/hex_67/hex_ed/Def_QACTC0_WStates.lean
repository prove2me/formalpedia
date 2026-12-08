-- Prove2me | Definitions.hex_67.hex_ed.Def_QACTC0_WStates
-- name    : QACTC0_WStates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:06.402365+00:00
-- url     : https://prove2.me/theorems/67ed1dfa-cdd8-50af-894a-43dd88e381a9
-- title:
--   The states $|W\rangle$, $|W_x\rangle$, $|\phi_x\rangle=|x\rangle|W_x\rangle^{\otimes m}$ and $|\rho_x\rangle$
-- statement:
--   The states of §4 and Appendix C (pp. 14, 15, 24, 25).
--
--   * $|W\rangle=n^{-1/2}\sum_{i\in[n]}|e_i\rangle$, $e_i=0^{i-1}10^{n-i}$ (p. 14) — the published Dicke vector $|D_{n,1}\rangle$ (`GeoQAC.Supplement.dickeVec n 1`).
--   * $|W_x\rangle=n^{-1/2}\sum_i(-1)^{x_i}|e_i\rangle$ (p. 15) and $|W_x\rangle^{\otimes m}$.
--   * $|\phi_x\rangle=|x\rangle\otimes|W_x\rangle^{\otimes m}$ (Eq. (6), p. 24).
--   * For $a\in[n]^m$, $A_a\in\{0,1\}^{n\times m}$ has $j$-th column $e_{a_j}$; with the truncated parity $f_t$,
--   $$|\rho_x\rangle=n^{-m/2}\sum_{a\in[n]^m}(-1)^{x_1f_t(A_a[1])+\cdots+x_nf_t(A_a[n])}|A_a\rangle\qquad(\text{Eq. (9), p. 25}).$$
--   * $v\otimes|0\cdots0\rangle$: a vector padded with $|0\rangle$ ancillas.
--
--   **Formalization Note** The $m$ W-registers form an $n\times m$ bit matrix stored as a configuration $y:[m]\times[n]\to\{0,1\}$ with $y(j,i)=A[i][j]$: register $j$ is the column $i\mapsto y(j,i)$, row $i$ is $j\mapsto y(j,i)$. Signs $(-1)^{\sum_i x_ig_i}$ are written $(-1)^{\#\{i:\,x_i=g_i=1\}}$.
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, §4, pp. 14–15; Appendix C.1, Eq. (6), p. 24, Eq. (9), p. 25

import Mathlib
import Definitions.hex_e9.hex_2f.Def_GeoQAC_Supplement_catVec
import Definitions.hex_97.hex_91.Def_QACTC0_BoolFns

/-!
# The `|W⟩` state, `|W_x⟩`, `|φ_x⟩ = |x⟩|W_x⟩^{⊗m}` and the truncated state `|ρ_x⟩`

Grier, Morris, Wu, arXiv:2601.03243v1, §4, p. 14: "`|W⟩ = n^{−1/2} Σ_{i∈[n]} |e_i⟩` where
`e_i = 0^{i−1} 1 0^{n−i}`." Proof of Lemma 18, p. 15: "`|W_x⟩ = n^{−1/2} Σ_{i=1}^n (−1)^{x_i}|e_i⟩`."
Appendix C.1, Eq. (6), p. 24: "`|φ_x⟩ = |x⟩ ⊗ |W_x⟩^{⊗m}`". p. 24–25: "we use `A ∈ {0,1}^{n×m}` to
denote a binary matrix of `n` rows and `m` columns. For each `i ∈ [n]`, we use `A[i]` to denote the
`i`th row of `A`. For `a ∈ [n]^m`, we associate it with a matrix `A_a ∈ {0,1}^{n×m}` by setting the
`j`th column as the indicator vector `e_{a_j}`." Eq. (9), p. 25:
"`|ρ_x⟩ = n^{−m/2} Σ_{a∈[n]^m} (−1)^{x_1·f(A_a[1]) + ⋯ + x_n·f(A_a[n])} |A_a⟩`", with `f` the truncated
parity `f_t` (p. 25).

**Formalization Note.**
* Vectors are functions on configurations. `|W_n⟩` is the published Dicke vector
  `GeoQAC.Supplement.dickeVec n 1` (`|D_{n,1}⟩ = n^{−1/2} Σ_{|t|=1} |t⟩`); it is a unit vector for
  `n ≥ 1`.
* The `m` W-registers of Appendix C form the `n × m` bit matrix `A`, stored as a configuration
  `y : Fin m × Fin n → Bool` with `y (j, i) = A[i][j]`: register (column) `j` is `fun i => y (j, i)`
  and row `i` is `fun j => y (j, i)`. `|A_a⟩` is the configuration `y (j, i) = [a_j = i]`.
* The sign `(−1)^{Σ_i x_i·g_i}` is written `(−1)^{#{i : x_i = 1 ∧ g_i = 1}}`.
* `padZeros v` is `v ⊗ |0…0⟩` on extra qubits.
-/

namespace QACTC0

open GeoQAC.Supplement

/-- The `n`-qubit `|W⟩` state `n^{−1/2} Σ_i |e_i⟩` (p. 14), the published Dicke vector `D_{n,1}`. -/
noncomputable def wState (n : ℕ) : (Fin n → Bool) → ℂ :=
  dickeVec n 1

/-- `|W_x⟩ = n^{−1/2} Σ_i (−1)^{x_i} |e_i⟩` (p. 15). -/
noncomputable def wxState (n : ℕ) (x : Fin n → Bool) : (Fin n → Bool) → ℂ :=
  fun t => if hammingWeight t = 1 then
      ((Real.sqrt n)⁻¹ : ℂ) *
        (-1 : ℂ) ^ (Finset.univ.filter fun i => x i = true ∧ t i = true).card
    else 0

/-- `|W_x⟩^{⊗m}` on the `m` registers `fun i => y (j, i)`, `j ∈ Fin m`. -/
noncomputable def wxPow (n m : ℕ) (x : Fin n → Bool) : (Fin m × Fin n → Bool) → ℂ :=
  fun y => ∏ j : Fin m, wxState n x (fun i => y (j, i))

/-- `|φ_x⟩ = |x⟩ ⊗ |W_x⟩^{⊗m}` (Eq. (6), p. 24), on the `x` register `inl` and the `m` W-registers
`inr`. -/
noncomputable def phiState (n m : ℕ) (x : Fin n → Bool) :
    (Fin n ⊕ (Fin m × Fin n) → Bool) → ℂ :=
  fun y => (if ∀ i, y (Sum.inl i) = x i then 1 else 0) * wxPow n m x (fun p => y (Sum.inr p))

/-- The configuration `|A_a⟩` of `a ∈ [n]^m`: column `j` is the indicator vector `e_{a_j}`. -/
def matA {n m : ℕ} (a : Fin m → Fin n) : Fin m × Fin n → Bool :=
  fun p => decide (a p.1 = p.2)

/-- `|ρ_x⟩ = n^{−m/2} Σ_{a ∈ [n]^m} (−1)^{Σ_i x_i f_t(A_a[i])} |A_a⟩` (Eq. (9), p. 25), with the
truncated parity `f_t` (`truncParity m t`). -/
noncomputable def rhoState (n m t : ℕ) (x : Fin n → Bool) : (Fin m × Fin n → Bool) → ℂ :=
  fun y => by
    classical
    exact if ∃ a : Fin m → Fin n, y = matA a then
      ((Real.sqrt n ^ m)⁻¹ : ℂ) *
        (-1 : ℂ) ^ (Finset.univ.filter fun i =>
          x i = true ∧ truncParity m t (fun j => y (j, i)) = true).card
    else 0

/-- `v ⊗ |0…0⟩`: the vector `v` on the qubits `A`, tensored with `|0⟩` on the qubits `B`. -/
noncomputable def padZeros {A B : Type} (v : (A → Bool) → ℂ) : (A ⊕ B → Bool) → ℂ :=
  fun y => by
    classical
    exact v (fun a => y (Sum.inl a)) * (if ∀ b, y (Sum.inr b) = false then 1 else 0)

end QACTC0


