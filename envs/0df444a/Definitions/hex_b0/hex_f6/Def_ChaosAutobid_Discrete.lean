-- Prove2me | Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete
-- name    : ChaosAutobid_Discrete
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:27.563629+00:00
-- url     : https://prove2.me/theorems/b0f61651-08b9-5a9f-bd0e-c6d773d1f63d
-- title:
--   Instances (9) and V = [[1,1/k],[1/k,1]] with their diagonal maps under (7); Ricker and logistic maps; Schwarzian; the unit-density single-bidder instance
-- statement:
--   **Instance (9)** (§4.1): two autobidders, two items, $V = \begin{pmatrix} v & 1 \\ 1 & v\end{pmatrix}$, $v > 1$, no reserves; its **map** $F(m)$ is either coordinate of the update (7) at the diagonal profile $(m, m)$, computed from the auction. **Ricker instance** (§4.2): $V = \begin{pmatrix} 1 & 1/k \\ 1/k & 1\end{pmatrix}$, $k > 1$, with the same diagonal map under (7). The **Ricker model** is $N \mapsto N\exp(r(1 - N/K))$, the **logistic map** is $x \mapsto r x(1-x)$, and the **Schwarzian derivative** of a $C^3$ map is $S_F = F'''/F' - \tfrac32 (F''/F')^2$. The **unit-density instance** (§4.2, p. 20) has a single autobidder, no finite items and one continuum of unit-value items with reserve-price density $\rho \equiv 1$ on $[0, \infty)$.
--
--   **Formalization Note** The Schwarzian is defined where $F' \ne 0$; at a critical point Lean's $x/0 = 0$ gives $0$.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, eq. (9) p. 16 (PDF 18); Schwarzian p. 17 (PDF 19); Ricker model p. 19 (PDF 21); unit density and logistic map p. 20 (PDF 22)

import Mathlib
import Definitions.hex_1a.hex_3e.Def_ChaosAutobid_Dynamics

namespace ChaosAutobid

/-- The symmetric instance (9) (§4.1, p. 16, PDF 18): two autobidders and two items with valuation
matrix `V = [[v, 1], [1, v]]`, `v > 1` (autobidder `i` prefers item `i`), and no reserve prices. -/
def instance9 (v : ℝ) (hv : 1 < v) : Instance 2 2 where
  val := ![![v, 1], ![1, v]]
  val_nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  reserve := fun _ => none
  reserve_nonneg := by simp

/-- The map associated with (7) under the valuation profile (9) (pp. 16–17, PDF 18–19): the update
of either coordinate of the entropic dynamics (7) at the diagonal profile `(m, m)`, i.e.
`F(m) = m · exp(η u_1(m, m))`, computed from the auction (allocation (1), payments, utilities). -/
noncomputable def map9 (v : ℝ) (hv : 1 < v) (η : ℝ) (m : ℝ) : ℝ :=
  (instance9 v hv).toSystem.entropicStep η (fun _ => m) 0

/-- The instance of Theorem 4.5 (§4.2, p. 19, PDF 21): two autobidders and two items with valuation
matrix `V = [[1, 1/k], [1/k, 1]]`, `k > 1`, and no reserve prices. -/
noncomputable def instanceRicker (k : ℝ) (hk : 1 < k) : Instance 2 2 where
  val := ![![1, 1 / k], ![1 / k, 1]]
  val_nonneg := by
    have : (0 : ℝ) ≤ 1 / k := by positivity
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> positivity
  reserve := fun _ => none
  reserve_nonneg := by simp

/-- The map of (7) on the diagonal of the instance `instanceRicker k`: the update of either
coordinate of (7) at the profile `(m, m)`, computed from the auction. -/
noncomputable def rickerDiag (k : ℝ) (hk : 1 < k) (η : ℝ) (m : ℝ) : ℝ :=
  (instanceRicker k hk).toSystem.entropicStep η (fun _ => m) 0

/-- The Ricker model (§4.2, p. 19, PDF 21) with intrinsic growth rate `r` and carrying capacity `K`:
`N ↦ N exp(r (1 − N/K))`. -/
noncomputable def ricker (r K N : ℝ) : ℝ := N * Real.exp (r * (1 - N / K))

/-- The logistic map `x ↦ r x (1 − x)` (§4.2, p. 20, PDF 22; Appendix A.5, p. 28, PDF 30). -/
def logistic (r x : ℝ) : ℝ := r * x * (1 - x)

/-- The Schwarzian derivative `S_F = F'''/F' − (3/2) (F''/F')²` of a `C³` map (p. 17, PDF 19;
Definition A.6, p. 28, PDF 30).

**Formalization Note** It is defined where `F' ≠ 0`; at a critical point Lean's `x / 0 = 0` gives
the value `0`, which is not the paper's (undefined) value. -/
noncomputable def schwarzian (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 3 F x / deriv F x - 3 / 2 * (iteratedDeriv 2 F x / deriv F x) ^ 2

/-- The instance of Theorem 4.8 (§4.2, p. 20, PDF 22): a single autobidder, no finite items, and one
continuum of items valued `1` per unit with constant reserve-price density `ρ ≡ 1` on `[0, ∞)`. -/
noncomputable def unitDensitySystem : System 1 where
  k := 0
  inst :=
    { val := fun _ => Fin.elim0
      val_nonneg := fun _ j => Fin.elim0 j
      reserve := Fin.elim0
      reserve_nonneg := fun j => Fin.elim0 j }
  ncont := 1
  cont := fun _ =>
    { owner := 0
      density := fun _ => 1
      density_nonneg := fun _ => zero_le_one
      integrableOn := fun _ => continuous_const.integrableOn_Icc }

end ChaosAutobid


