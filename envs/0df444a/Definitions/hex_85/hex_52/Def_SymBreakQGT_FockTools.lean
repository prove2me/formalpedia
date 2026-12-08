-- Prove2me | Definitions.hex_85.hex_52.Def_SymBreakQGT_FockTools
-- name    : SymBreakQGT_FockTools
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:53.421482+00:00
-- url     : https://prove2.me/theorems/8552c735-f2ab-512f-8b71-86918b4b6a68
-- title:
--   Coherent states, number projectors, ladder operators a†(X), a(X), B(X), the scales L_n, N_n, β̄, δ_n of (J.316) and the thermal P-measure (J.373)
-- statement:
--   # Fock-space tools for Appendix J 4: coherent states, number projectors, ladder operators,
--   # the cutoff scales of (J.316) and the thermal P-representation measure
--
--   Yamaguchi–Tajima, arXiv:2609.11926v3, Eqs. (I.44), (J.265), (J.316)-(J.323), (J.370)-(J.378)
--   (SM pp. 81, 86-87, 91; PDF 91, 96-97, 101).
--
--   Fock vectors and operators are coefficient arrays in the number basis `|x⟩`, `x : M → ℕ`.
--
--   * `numTot x = Σ_j x_j`; `projLe N = P_{≤N}`, `projEq m = Π_m` (projections onto total number
--     `≤ N`, `= m`).
--   * `coherentVec z` — `|Z⟩ = e^{−‖Z‖²/2} Σ_k Z^{⊗k}/√k!`, coefficients
--     `e^{−‖z‖²/2} Π_j z_j^{x_j}/√(x_j!)` (J.320), (J.370).
--   * `fockNorm v = (Σ_x |v_x|²)^{1/2}`; `arrMulVec A v`, `arrMul A B` — array products (`tsum`s).
--   * `creationOp z = a†(Z) = Σ_j z_j a_j†`, `annihilationOp z = a(Z) = Σ_j z̄_j a_j` (I.44);
--     `bOp z = B(Z) = a†(Z) − a(Z)` (J.321).
--   * `cutL η n = L_n = ⌊n^η⌋`, `cutN η n = N_n = ⌊L_n/2⌋` (J.318), `betaBar β η = (β + η/2)/2` (J.317),
--     `deltaN α η n = n^{α−1+2η} + n^{−1/2+3η}` (J.265), (J.319); `ScaleConditions η β α` — (J.316):
--     `0 < η < 1/6`, `0 ≤ β < η/2`, `1/2 < α < 1 − 2η`.
--   * `ThMode μ` — the thermal modes `(k, l) ∈ J` with `μ_l > 0` (`K_th`); `thermalP μ` — the Gaussian
--     measure `dμ(Y) = Π_j (e^{β_j} − 1)/π · e^{−(e^{β_j} − 1)|y_j|²} d²y_j`, `e^{β_j} = μ_k/μ_l` (J.373);
--     `embedTh` — `ι : K_th → K_hor`, `ι(Y) = (Y, 0)`.
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Eqs. (J.265), (J.316)-(J.323), (J.370)-(J.378), SM pp. 81, 86-87, 91

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

/-!
# Fock-space tools for Appendix J 4: coherent states, number projectors, ladder operators,
# the cutoff scales of (J.316) and the thermal P-representation measure

Yamaguchi–Tajima, arXiv:2609.11926v3, Eqs. (I.44), (J.265), (J.316)-(J.323), (J.370)-(J.378)
(SM pp. 81, 86-87, 91; PDF 91, 96-97, 101).

Fock vectors and operators are coefficient arrays in the number basis `|x⟩`, `x : M → ℕ`.

* `numTot x = Σ_j x_j`; `projLe N = P_{≤N}`, `projEq m = Π_m` (projections onto total number
  `≤ N`, `= m`).
* `coherentVec z` — `|Z⟩ = e^{−‖Z‖²/2} Σ_k Z^{⊗k}/√k!`, coefficients
  `e^{−‖z‖²/2} Π_j z_j^{x_j}/√(x_j!)` (J.320), (J.370).
* `fockNorm v = (Σ_x |v_x|²)^{1/2}`; `arrMulVec A v`, `arrMul A B` — array products (`tsum`s).
* `creationOp z = a†(Z) = Σ_j z_j a_j†`, `annihilationOp z = a(Z) = Σ_j z̄_j a_j` (I.44);
  `bOp z = B(Z) = a†(Z) − a(Z)` (J.321).
* `cutL η n = L_n = ⌊n^η⌋`, `cutN η n = N_n = ⌊L_n/2⌋` (J.318), `betaBar β η = (β + η/2)/2` (J.317),
  `deltaN α η n = n^{α−1+2η} + n^{−1/2+3η}` (J.265), (J.319); `ScaleConditions η β α` — (J.316):
  `0 < η < 1/6`, `0 ≤ β < η/2`, `1/2 < α < 1 − 2η`.
* `ThMode μ` — the thermal modes `(k, l) ∈ J` with `μ_l > 0` (`K_th`); `thermalP μ` — the Gaussian
  measure `dμ(Y) = Π_j (e^{β_j} − 1)/π · e^{−(e^{β_j} − 1)|y_j|²} d²y_j`, `e^{β_j} = μ_k/μ_l` (J.373);
  `embedTh` — `ι : K_th → K_hor`, `ι(Y) = (Y, 0)`.
-/

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable

namespace SymBreakQGT

variable {M : Type} [Fintype M]

/-- The total particle number `Σ_j x_j`. -/
def numTot (x : M → ℕ) : ℕ := ∑ j, x j

/-- `P_{≤N}`: the projection onto total particle number `≤ N`. -/
def projLe (N : ℕ) : Matrix (M → ℕ) (M → ℕ) ℂ :=
  Matrix.diagonal fun x => if numTot x ≤ N then 1 else 0

/-- `Π_m`: the projection onto the `m`-particle sector. -/
def projEq (m : ℕ) : Matrix (M → ℕ) (M → ℕ) ℂ :=
  Matrix.diagonal fun x => if numTot x = m then 1 else 0

/-- The coherent state `|Z⟩` in the number basis (J.320), (J.370). -/
def coherentVec (z : M → ℂ) : (M → ℕ) → ℂ :=
  fun x => (Real.exp (-(∑ j, ‖z j‖ ^ 2) / 2) : ℂ) *
    ∏ j, z j ^ x j / (Real.sqrt (Nat.factorial (x j)) : ℂ)

/-- The Fock-space norm `(Σ_x |v_x|²)^{1/2}`. -/
def fockNorm {I : Type} (v : I → ℂ) : ℝ := Real.sqrt (∑' x, ‖v x‖ ^ 2)

/-- `A v` for a coefficient array and a coefficient vector. -/
def arrMulVec {I : Type} (A : Matrix I I ℂ) (v : I → ℂ) : I → ℂ := fun x => ∑' y, A x y * v y

/-- `A B` for coefficient arrays. -/
def arrMul {I : Type} (A B : Matrix I I ℂ) : Matrix I I ℂ := Matrix.of fun x y => ∑' w, A x w * B w y

variable [DecidableEq M]

/-- `a†(Z) = Σ_j z_j a_j†`, `a_j†|x⟩ = √(x_j + 1) |x + e_j⟩` (I.44). -/
def creationOp (z : M → ℂ) : Matrix (M → ℕ) (M → ℕ) ℂ :=
  Matrix.of fun y x => ∑ j, if y = Function.update x j (x j + 1) then
    z j * (Real.sqrt (x j + 1 : ℝ) : ℂ) else 0

/-- `a(Z) = Σ_j z̄_j a_j`, `a_j|x⟩ = √x_j |x − e_j⟩` (I.44). -/
def annihilationOp (z : M → ℂ) : Matrix (M → ℕ) (M → ℕ) ℂ :=
  Matrix.of fun y x => ∑ j, if 1 ≤ x j ∧ y = Function.update x j (x j - 1) then
    star (z j) * (Real.sqrt (x j : ℝ) : ℂ) else 0

/-- `B(Z) = a†(Z) − a(Z)` (J.321). -/
def bOp (z : M → ℂ) : Matrix (M → ℕ) (M → ℕ) ℂ := creationOp z - annihilationOp z

/-- `L_n = ⌊n^η⌋` (J.265). -/
def cutL (η : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ η⌋₊

/-- `N_n = ⌊L_n/2⌋` (J.318). -/
def cutN (η : ℝ) (n : ℕ) : ℕ := cutL η n / 2

/-- `β̄ = (β + η/2)/2` (J.317). -/
def betaBar (β η : ℝ) : ℝ := (β + η / 2) / 2

/-- `δ_n = n^{α−1+2η} + n^{−1/2+3η}` (J.265), (J.319). -/
def deltaN (α η : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (α - 1 + 2 * η) + (n : ℝ) ^ (-(1 / 2 : ℝ) + 3 * η)

/-- The scale conditions (J.316): `0 < η < 1/6`, `0 ≤ β < η/2`, `1/2 < α < 1 − 2η`. -/
def ScaleConditions (η β α : ℝ) : Prop :=
  0 < η ∧ η < 1 / 6 ∧ 0 ≤ β ∧ β < η / 2 ∧ 1 / 2 < α ∧ α < 1 - 2 * η

section Thermal

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The thermal modes `(k, l) ∈ J` with `μ_l > 0` (the labels of `K_th`). -/
def ThMode (μ : d → ℝ) : Type := {j : JMode μ // 0 < μ j.1.2}

instance (μ : d → ℝ) : Fintype (ThMode μ) := by unfold ThMode; infer_instance

/-- The embedding `ι : K_th → K_hor`, `ι(Y) = (Y, 0)`. -/
def embedTh {μ : d → ℝ} (y : ThMode μ → ℂ) : JMode μ → ℂ :=
  fun j => if h : 0 < μ j.1.2 then y ⟨j, h⟩ else 0

/-- The Glauber–Sudarshan Gaussian measure on `K_th`,
`dμ(Y) = Π_j (e^{β_j} − 1)/π · e^{−(e^{β_j} − 1)|y_j|²} d²y_j`, `e^{β_j} = μ_k/μ_l` (J.373). -/
def thermalP (μ : d → ℝ) : Measure (ThMode μ → ℂ) :=
  Measure.pi fun j : ThMode μ =>
    (volume : Measure ℂ).withDensity fun y =>
      ENNReal.ofReal ((μ j.1.1.1 / μ j.1.1.2 - 1) / Real.pi *
        Real.exp (-((μ j.1.1.1 / μ j.1.1.2 - 1) * ‖y‖ ^ 2)))

end Thermal

end SymBreakQGT


