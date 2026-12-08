-- Prove2me | Definitions.hex_71.hex_6a.Def_PerfCompQPS_FixedCI
-- name    : PerfCompQPS_FixedCI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:16.877664+00:00
-- url     : https://prove2.me/theorems/716ab04d-0799-53bc-975f-9c452fafe106
-- title:
--   The calibration channel R, the channel N_qq and the fixed target σ_qq of the FixedCI instance Q_qq
-- statement:
--   Input register $\mathsf X=(\mathsf A,\mathsf M',\mathsf W)$ with $\mathsf A$ one qubit, $\mathsf M'$ any finite register and $\mathsf W$ of $w$ qubits; $E$ an operator on $(\mathsf M',\mathsf W)$ (the acceptance effect). Output register $\mathsf Y=(\mathsf F,\mathsf Z,\mathsf W)$ with qubits $\mathsf F$, $\mathsf Z$.
--   - $\gamma_\rho:=\operatorname{Tr}((|1\rangle\langle1|_{\mathsf A}\otimes E)\rho)$ (real part).
--   - $R(\rho):=(1-\gamma_\rho)|0\rangle\langle0|_{\mathsf Z}+\gamma_\rho|1\rangle\langle1|_{\mathsf Z}$.
--   - $N_{qq}(\rho):=\tfrac12|0\rangle\langle0|_{\mathsf F}\otimes\tfrac{I_{\mathsf Z}}2\otimes\operatorname{Tr}_{\setminus\mathsf W}(\rho)+\tfrac12|1\rangle\langle1|_{\mathsf F}\otimes R(\rho)_{\mathsf Z}\otimes\tfrac{I_{\mathsf W}}{\dim\mathsf W}$.
--   - $\sigma_{qq}:=I_{\mathsf Y}/2^{w+2}$.
--
--   **Formalization Note** $\operatorname{Tr}_{\setminus\mathsf W}$ is the published partial trace over the left factor $(\mathsf A,\mathsf M')$.
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Section 4.1, p. 17

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_b7.hex_34.Def_NovyPQZK_Main_Fidelity

open Matrix

/-!
# The calibration channel `R`, the channel `N_qq` and the target `σ_qq`

Liu and Vidick, arXiv:2609.15926v3, §4.1, p. 17. The input register is `X = (A, M', W)`: a qubit
`A` (the calibration qubit of Lemma 2.5), the prover's message `M'` (any finite basis `μ`) and the
verifier's private register `W` of `w` qubits holding the retained EPR halves. `E` is the acceptance
effect of the verifier's final action on `(M', W)`. The output register is `Y = (F, Z, W)` with
qubits `F` (flag) and `Z` (decision). Matrices on `X` are indexed by `(Bool × μ) × Basis w`, on `Y`
by `(Bool × Bool) × Basis w` (`false` = `|0⟩`, `true` = `|1⟩`).

`Tr_{∖W}` is the published partial trace over the left factor (`WildeQIT.partialTraceLeft`); the
fidelity is the published root fidelity `F(ρ, σ) = Tr √(√ρ σ √ρ)` (`NovyPQZK.Main.fidelity`), the
paper's `F(ρ₀, ρ₁) := Tr|√ρ₀ √ρ₁|` (p. 10), and `F²` is its square.
-/

namespace PerfCompQPS

/-- `γ_ρ := Tr((|1⟩⟨1|_A ⊗ E) ρ)` (p. 17). -/
noncomputable def calibGamma {μ : Type} [Fintype μ] {w : ℕ}
    (E : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ)
    (ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ) : ℝ :=
  ((Matrix.of fun (x x' : (Bool × μ) × (Fin w → Bool)) =>
      if x.1.1 = true ∧ x'.1.1 = true then E (x.1.2, x.2) (x'.1.2, x'.2) else 0) * ρ).trace.re

/-- The calibration channel `R(ρ) := (1 − γ_ρ)|0⟩⟨0|_Z + γ_ρ|1⟩⟨1|_Z` (p. 17). -/
noncomputable def calibR {μ : Type} [Fintype μ] {w : ℕ}
    (E : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ)
    (ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ) :
    Matrix Bool Bool ℂ :=
  Matrix.diagonal fun z => if z then (calibGamma E ρ : ℂ) else 1 - (calibGamma E ρ : ℂ)

/-- `N_qq(ρ) := ½|0⟩⟨0|_F ⊗ I_Z/2 ⊗ Tr_{∖W}(ρ) + ½|1⟩⟨1|_F ⊗ R(ρ)_Z ⊗ I_W/dim(W)` (p. 17). -/
noncomputable def nqq {μ : Type} [Fintype μ] {w : ℕ}
    (E : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ)
    (ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ) :
    Matrix ((Bool × Bool) × (Fin w → Bool)) ((Bool × Bool) × (Fin w → Bool)) ℂ :=
  Matrix.of fun y y' =>
    if y.1.1 = y'.1.1 then
      (if y.1.1 then
        (1 / 2 : ℂ) * calibR E ρ y.1.2 y'.1.2 * (if y.2 = y'.2 then ((2 : ℂ) ^ w)⁻¹ else 0)
      else
        (1 / 2 : ℂ) * (if y.1.2 = y'.1.2 then 1 / 2 else 0) *
          WildeQIT.partialTraceLeft ρ y.2 y'.2)
    else 0

/-- The fixed target `σ_qq := I_F/2 ⊗ I_Z/2 ⊗ I_W/dim(W) = I_Y/2^{w+2}` (p. 17). -/
noncomputable def sigmaQQ (w : ℕ) :
    Matrix ((Bool × Bool) × (Fin w → Bool)) ((Bool × Bool) × (Fin w → Bool)) ℂ :=
  ((2 : ℂ) ^ (w + 2))⁻¹ • (1 : Matrix _ _ ℂ)

end PerfCompQPS


