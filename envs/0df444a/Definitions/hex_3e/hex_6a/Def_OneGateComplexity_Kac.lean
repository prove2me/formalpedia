-- Prove2me | Definitions.hex_3e.hex_6a.Def_OneGateComplexity_Kac
-- name    : OneGateComplexity_Kac
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:30.279516+00:00
-- url     : https://prove2.me/theorems/3e6a093a-9397-51fb-b71e-9a6b5676163b
-- title:
--   Kac's random walk on $SO(N)$ and the orthogonal circuit complexity
-- statement:
--   **Kac's walk** (p. 20): each step picks a uniformly random pair of distinct coordinates $i\ne j$ of $\mathbb R^N$, $N=2^n$, and a uniform angle $\theta$, and applies the rotation by $\theta$ in the $i$–$j$ plane ($e_i\mapsto\cos\theta\,e_i+\sin\theta\,e_j$, $e_j\mapsto-\sin\theta\,e_i+\cos\theta\,e_j$). The pair is drawn as an ordered pair; reversing it replaces $\theta$ by $-\theta$, which preserves the uniform law, so the step law is that of an unordered pair. $U_T=R_T\cdots R_1$ for $T$ independent steps.
--
--   **Complexity on $SO(N)$** (p. 21): $C_\epsilon(U)$ is the minimum number of 2-local orthogonal gates (an element of $O(4)$ acting on an arbitrary pair of qubits, identity elsewhere) whose product is within operator-norm distance $\epsilon$ of $U$ ($\infty$ if impossible).
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Section 6, pp. 20–21

import Mathlib
import Definitions.hex_17.hex_39.Def_OneGateComplexity_Circuits

open Matrix MeasureTheory

namespace OneGateComplexity

/-!
# Kac's random walk on `SO(N)` and the orthogonal circuit complexity

arXiv:2609.17457v1, Section 6 (pp. 20–21).

* One step: a uniformly random pair of distinct coordinates `i ≠ j` of `ℝ^N` (`N = 2^n`,
  coordinates `Idx n`) and a uniform angle `θ`; apply the rotation by `θ` in the `i`–`j` plane.
  The pair is drawn as an ordered pair `(i, j)`; the reversed pair gives the rotation by `−θ`, and
  `θ ↦ −θ` preserves the uniform law, so the step law is that of the unordered pair. `θ` is
  uniform on `ℝ/(2πℤ)`, which is the uniform law on `[0, 2π)`.
* `U_T = R_T ⋯ R_1` for `T` independent steps (`kacLaw n T`, `kacU`).
* `C^O_ε(U)`: the least number of 2-local orthogonal gates (an element of `O(4)` acting on an
  arbitrary pair of qubits, identity elsewhere; real matrices) whose product is within operator
  norm `ε` of `U` (`⊤` if impossible).
-/

/-- Ordered pairs of distinct coordinates of `ℝ^N`, `N = 2^n`. -/
abbrev CoordPair (n : ℕ) := {p : Idx n × Idx n // p.1 ≠ p.2}

/-- The rotation by `θ` in the `i`–`j` coordinate plane, `p = (i, j)`:
`e_i ↦ cos θ e_i + sin θ e_j`, `e_j ↦ −sin θ e_i + cos θ e_j`, other basis vectors fixed. -/
noncomputable def givens {n : ℕ} (p : CoordPair n) (θ : Angle) : Matrix (Idx n) (Idx n) ℝ := by
  classical
  exact fun x y =>
    if x = p.1.1 ∧ y = p.1.1 then Real.Angle.cos θ
    else if x = p.1.2 ∧ y = p.1.2 then Real.Angle.cos θ
    else if x = p.1.1 ∧ y = p.1.2 then -Real.Angle.sin θ
    else if x = p.1.2 ∧ y = p.1.1 then Real.Angle.sin θ
    else if x = y then 1 else 0

/-- The rotation of one Kac step `(pair, angle)`. -/
noncomputable def kacStep {n : ℕ} (s : CoordPair n × Angle) : Matrix (Idx n) (Idx n) ℝ :=
  givens s.1 s.2

/-- Law of the `T`-step Kac walk path: independent uniform pairs of distinct coordinates and
independent uniform angles. -/
noncomputable def kacLaw (n T : ℕ) : Measure (Fin T → CoordPair n × Angle) :=
  Measure.pi fun _ => (ProbabilityTheory.uniformOn (Set.univ : Set (CoordPair n))).prod angleUnif

/-- `U_T = R_T ⋯ R_1 ∈ SO(N)`, the `T`-step Kac walk. -/
noncomputable def kacU {n T : ℕ} (ω : Fin T → CoordPair n × Angle) : Matrix (Idx n) (Idx n) ℝ :=
  prefixProd kacStep ω T

/-- The special orthogonal group `SO(N)`, `N = 2^n`. -/
abbrev SON (n : ℕ) := Matrix.specialOrthogonalGroup (Idx n) ℝ

/-- A 2-local orthogonal gate: an element of `O(4)` on a pair of qubits. -/
abbrev OGate (n : ℕ) := Pair n × O4

/-- The `N × N` real matrix of a 2-local orthogonal gate. -/
noncomputable def ogateMat {n : ℕ} (G : OGate n) : Matrix (Idx n) (Idx n) ℝ :=
  embed2 G.1 (G.2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)

/-- `U` is approximated within operator-norm error `ε` by a product of `r` 2-local orthogonal
gates. -/
def ApproxByO {n : ℕ} (ε : ℝ) (U : Matrix (Idx n) (Idx n) ℝ) (r : ℕ) : Prop :=
  ∃ W : Fin r → OGate n, opNorm (U - prefixProd ogateMat W r) ≤ ε

/-- `C_ε(U)` on `SO(N)` (Section 6): the minimum number of 2-local orthogonal gates required to
approximate `U` within operator-norm error `ε` (`⊤` if impossible). -/
noncomputable def complexityO {n : ℕ} (ε : ℝ) (U : Matrix (Idx n) (Idx n) ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ApproxByO ε U r), (r : ℕ∞)

end OneGateComplexity


