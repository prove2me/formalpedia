-- Prove2me | Definitions.hex_b6.hex_65.Def_ChanTomoPT_Sec51
-- name    : ChanTomoPT_Sec51
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:08.871481+00:00
-- url     : https://prove2.me/theorems/b665affb-5b81-51cd-8945-e10bd87c67a8
-- title:
--   Section 5 conventions, $\kappa$, and the Type I channel construction of Section 5.1 (Eqs. (56)-(58))
-- statement:
--   $\kappa=\min\{(rd_2-d_1)/d_1,1\}$; the row-major identification $g$ of $[d_2]\times[r]$ with $[rd_2]$; for $U\in\mathbb U_{d_1'}$ ($d_1'=2\lfloor d_1/2\rfloor$), $V_{\varepsilon,U}=V_0+\varepsilon U\Delta U^\dagger:H_A\to H_B\otimes H_{anc}$ with $V_0$, $\Delta$ of Section 4.1.1 for $d=d_1$, $D=rd_2$ (Eq. (58)).
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Notation 5.1, p. 37; Section 5.1.1, pp. 38-39

import Mathlib
import Definitions.hex_d0.hex_79.Def_ChanTomoPT_TypeI

open Matrix

namespace ChanTomoPT

/-!
# Section 5 conventions and the Type I construction of Section 5.1.1 (Eqs. (56)–(58))

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, Notation 5.1, p. 37 and §5.1.1, pp. 38–39.

`H_A = ℂ^{d1}`, `H_B = ℂ^{d2}`, `H_anc = ℂ^r` with bases indexed from `0` (the paper's `|1⟩, …`
shifted by one). An operator `H_A → H_B ⊗ H_anc` is a matrix with rows `Fin d2 × Fin r`
(output, ancilla) and columns `Fin d1`. The row-major map `g : [d1] → [d2] × [r]`,
`g(i) = (⌊(i−1)/r⌋ + 1, i − r⌊(i−1)/r⌋)` (p. 38) is, 0-based, `g(i) = (⌊i/r⌋, i mod r)`; its
inverse on `[d2] × [r]` is `(b, c) ↦ b r + c` (`rmIdx`). Under it `H_{B′} = H_B ⊗ H_anc` and `H_A`
is the subspace `H_{B′}[1 : d1]` (Eq. (56)). The regime `d1 ≤ r d2 ≤ (4/3) d1` and the standing
assumption (55) `r ≤ d1 d2 / 2` are hypotheses of the statements.
-/

/-- `κ = min{(r d2 − d1)/d1, 1} = min{τ − 1, 1}` (Table 4, p. 38; pp. 44, 52). -/
noncomputable def kappa (d1 d2 r : ℕ) : ℝ := min (((r * d2 : ℕ) : ℝ) / d1 - 1) 1

/-- The row-major index `b r + c` of the basis vector `|b⟩_B ⊗ |c⟩_anc` (0-based), the inverse of
the paper's `g`. -/
def rmIdx {d2 r : ℕ} (bc : Fin d2 × Fin r) : ℕ := (bc.1 : ℕ) * r + bc.2

/-- `V₀ = √(1−ε²) ∑_{i ≤ d1′} |g(i)⟩⟨i|_A (+ |g(d1)⟩⟨d1|_A if d1 is odd)` with
`d1′ = 2⌊d1/2⌋` (p. 38). -/
noncomputable def V0_51 (d1 d2 r : ℕ) (ε : ℝ) : Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if rmIdx bc = (a : ℕ) then
    (if (a : ℕ) < dPrime d1 then (Real.sqrt (1 - ε ^ 2) : ℂ) else 1) else 0

/-- The diagonal of `Δ` (Eq. (57)) on `span{|1⟩, …, |d1′⟩}`: `i` on the first `⌊d1/2⌋` vectors,
`−i` on the next ones. -/
def deltaDiag51 (d1 : ℕ) : Matrix (Fin (dPrime d1)) (Fin (dPrime d1)) ℂ :=
  Matrix.diagonal fun j => if (j : ℕ) < d1 / 2 then Complex.I else -Complex.I

/-- `U Δ U†` for `U ∈ U_{d1′}` acting on `span{|g(1)⟩, …, |g(d1′)⟩}` of `H_{B′}` and on
`span{|1⟩_A, …, |d1′⟩_A}` (trivially elsewhere), Eqs. (57)–(58). -/
def UDU51 (d1 d2 r : ℕ) (U : Matrix (Fin (dPrime d1)) (Fin (dPrime d1)) ℂ) :
    Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if h : rmIdx bc < dPrime d1 ∧ (a : ℕ) < dPrime d1 then
    (U * deltaDiag51 d1 * Uᴴ) ⟨rmIdx bc, h.1⟩ ⟨a, h.2⟩ else 0

/-- The isometry `V_{ε,U} = U(V₀ + εΔ)U† = V₀ + ε U Δ U†`, `U ∈ U_{d1′}` (Eq. (58), p. 39). -/
noncomputable def V51 (d1 d2 r : ℕ) (ε : ℝ) (U : Matrix (Fin (dPrime d1)) (Fin (dPrime d1)) ℂ) :
    Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  V0_51 d1 d2 r ε + (ε : ℂ) • UDU51 d1 d2 r U

end ChanTomoPT


