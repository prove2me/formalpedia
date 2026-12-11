-- Prove2me | Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW
-- name    : CondExpCurvatureJump_9RBRVW
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T03:25:05.166371+00:00
-- url     : https://prove2.me/theorems/082c7041-ceaf-55f9-9127-e89c63a0837b
-- title:
--   Core Lean 4 Definitions for Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Qu
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations** (`ARR-2026-19FNZZM8CH9RBRVW`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/CondExpCurvatureJump.lean` ([AIRR.SCIENCE record `ARR-2026-19FNZZM8CH9RBRVW`](https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations", AIRR.SCIENCE record ARR-2026-19FNZZM8CH9RBRVW, https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/ — lean/CondExpCurvatureJump.lean (definitions)

/-!
# CondExpCurvatureJump.lean

Standalone `Init`-only Lean 4.36.0 formalization of all core algebraic,
variational, sum-of-squares, and certified-witness theorems for:

  "Universal Negative Curvature Jumps, Popa Commuting-Square Protection,
   and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations"

Zero external imports (strictly `Init`-only), zero `sorry`, zero warnings
under `lean -DwarningAsError=true`.
-/

namespace CondExpCurvatureJump

/-! ## Part I: Universal Variance-Splitting & Exact -1 Curvature-Jump Law -/

/-! ## Part II: Exact Two-Square Master SOS Proof of the Universal 3/2-Ancilla Law -/

/-- Exact cleared-denominator polynomial `8 * d * (d - 1)^2 * (G2_2/(pq))` for the
    `S_d`-symmetric Bell-state witness `X^(t)(a, b, c*)` with `H = J_d - I_d`.
    Recall:
      `G2_2/(pq) = ((3d+2)(d-1)/4) a^2 + ((d-1)(d-2)/2) ab + ((d-1)^2(d-2)/2) b^2`
                 `- (d(d-2)/2) b - d^2(d-2)/(4(d-1))`. -/
def bellG2Cleared (d a b : Int) : Int :=
  2 * d * (3 * d + 2) * (d - 1) * (d - 1) * (d - 1) * (a * a) +
  4 * d * (d - 1) * (d - 1) * (d - 1) * (d - 2) * (a * b) +
  4 * d * (d - 1) * (d - 1) * (d - 1) * (d - 1) * (d - 2) * (b * b) -
  4 * d * d * (d - 1) * (d - 1) * (d - 2) * b -
  2 * d * d * d * (d - 1) * (d - 2)

/-- Exact cleared-denominator polynomial `8 * d * (d - 1)^2 * (G1_2/(pq))` where
    `G1_2/(pq) = (d(d-1)/2) * (a + d/(d-1))^2`. -/
def bellG1Cleared (d a : Int) : Int :=
  4 * d * d * (d - 1) * ((d - 1) * a + d) * ((d - 1) * a + d)

/-- Exact two-square SOS polynomial matching `4 * d * bellG2Cleared + 3 * (d - 2) * bellG1Cleared`
    after factoring out `4 * d`:
    `d * (d - 2) * (2*(d-1)^2 * b + (d-1)*a - d)^2 + d * ((d-1)*(3*d-2)*a + d*(d-2))^2`. -/
def bellSosRHS (d a b : Int) : Int :=
  d * (d - 2) * (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d) *
                (2 * (d - 1) * (d - 1) * b + (d - 1) * a - d) +
  d * ((d - 1) * (3 * d - 2) * a + d * (d - 2)) *
      ((d - 1) * (3 * d - 2) * a + d * (d - 2))

/-! ## Part III: Popa Commuting-Square Protection & Exact Cross-Curvature Positivity -/

/-! ## Part IV: Exact Qubit (d = 2) Universal Positivity & Discriminant Theorem -/

/-! ## Part V: Exact Finite-Theta Cayley Witness & Unassisted Carlen-Maas Negative Curvature -/

/-- Exact Zero-Float Unassisted Carlen-Maas Geodesic Entropic Ricci Curvature Theorem (`d = 3`):
    For the rational Cayley rotation `U_{1/20} ∈ SO(3, ℚ)`, state
    `ρ = (3/4)|v⟩⟨v| + (1/12)I_3` (eigenvalues `5/6, 1/12, 1/12`, ratio `10`),
    and Hermitian tangent `Ψ = diag(0, -1, 1) + (1/20)(E01 + E10 - E02 - E20)`,
    the exact Daleckii-Krein metric and Ricci forms are:
      `A(u) = 1/4800 + (9/1600) u`
      `B(u) = 1817/7718400 - (39997/28729600) u + (399609/287296000) u^2`
    where `u = 1 / ln(10)`.
    We prove that for EVERY rational `u = num / den` (`den > 0`) in the certified
    `1 / ln(10)` bracket `[10000/23026, 10000/23025]`:
      1) `A(u) > 0`, AND
      2) `25 * B(u) + A(u) < 0` (i.e. `Ric_CM(ρ)[Ψ, Ψ] / A_ρ(Ψ, Ψ) < -1/25 = -0.04 < 0`).
    Scaling by `L = lcm(7718400, 287296000) = 173239488000` yields exact integers:
      - `L * (1/4800) = 36091560`, `L * (9/1600) = 974472120`
      - `L * (1817/7718400) = 40782565`, `L * (39997/28729600) = 241181910`
      - `L * (399609/287296000) = 240964227`. -/
def cmA_scaled (num den : Int) : Int :=
  36091560 * den + 974472120 * num

def cmB_scaled (num den : Int) : Int :=
  40782565 * den * den - 241181910 * num * den + 240964227 * num * num

end CondExpCurvatureJump


