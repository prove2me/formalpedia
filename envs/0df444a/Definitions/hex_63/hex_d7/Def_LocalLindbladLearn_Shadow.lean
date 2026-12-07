-- Prove2me | Definitions.hex_63.hex_d7.Def_LocalLindbladLearn_Shadow
-- name    : LocalLindbladLearn_Shadow
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:15.16628+00:00
-- url     : https://prove2.me/theorems/63d7aee1-62d2-5316-94df-cf586964f758
-- title:
--   Shadow record law and the single-shot PTM estimator (Eq. (8))
-- statement:
--   One shadow experiment at evolution time $t$ (Section 3.2, p. 20; Algorithm 1, lines 6–9, p. 22): prepare $\rho_{\mathrm{in}}=\bigotimes_{i=1}^n|\psi_i\rangle\langle\psi_i|$ with each $|\psi_i\rangle$ independent and uniform on $\{|0\rangle,|1\rangle,|+\rangle,|-\rangle,|{+i}\rangle,|{-i}\rangle\}$; apply $e^{t\mathcal L}$ once; measure qubit $i$ in an independent uniform basis $B_i\in\{X,Y,Z\}$, obtaining $o_i\in\{\pm1\}$. The record is $s=(\rho_{\mathrm{in}},B,o)$, and its probability is
--   $$\Pr[s]=6^{-n}\,3^{-n}\,\operatorname{tr}\Big(\bigotimes_i\tfrac{I+o_iP_{B_i}}{2}\;e^{t\mathcal L}(\rho_{\mathrm{in}})\Big).$$
--   The single-shot estimator of Eq. (8) is
--   $$\hat R_{vw}=\hat C_{\mathrm{in}}(w)\,\hat C_{\mathrm{out}}(v),\qquad \hat C_{\mathrm{in}}(w)=3^{\mathrm{wt}(w)}\operatorname{tr}(P_w\rho_{\mathrm{in}}),\qquad \hat C_{\mathrm{out}}(v)=\prod_{i\in\mathrm{supp}(v)}3\,o_i\,\mathbf 1[B_i=(P_v)_i].$$
--   The module also defines the expectation of a function of one record under this law.
--
--   **Formalization Note** A record is a triple of words (input choices in `Fin 6`, bases in `Fin 3`, outcomes in `Bool` with `true` $=+1$). The law is an explicit finite distribution on the $6^n3^n2^n$ records; the Born trace and $\operatorname{tr}(P_w\rho_{\mathrm{in}})$ are real, and their real parts are taken.
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Section 3.2, Eq. (8), p. 20 (PDF 22); Algorithm 1, lines 6–9 and 14, p. 22 (PDF 24)

import Mathlib
import Definitions.hex_c8.hex_cc.Def_LocalLindbladLearn_PauliLabels

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix

/-!
# The shadow experiment, its record law and the single-shot PTM estimator

Arad, Chen, Guo, Rebentrost, Yu, *Near-Optimal Learning of Local Lindbladians*,
arXiv:2606.20535v3, Section 3.2, Eq. (8) (p. 20, PDF 22) and Algorithm 1, lines 6–9
(p. 22, PDF 24).

One experiment at evolution time `t`: prepare `ρ_in = ⊗ᵢ |ψᵢ⟩⟨ψᵢ|`, each `|ψᵢ⟩` independent and
uniform on the six Pauli eigenstates `{|0⟩, |1⟩, |+⟩, |−⟩, |+i⟩, |−i⟩}`; apply `e^{tℒ}` once;
measure qubit `i` in an independent uniform basis `Bᵢ ∈ {X, Y, Z}`, obtaining `oᵢ ∈ {±1}` with the
Born probabilities. The record is `s = (ρ_in, B, o)`.
-/

noncomputable section

namespace LocalLindbladLearn

open LindbladTolerant.Testing

/-- A raw shadow record `s = (ρ_in, B, o)`: the input-state choices (`Fin 6` per qubit, in the
order `|0⟩, |1⟩, |+⟩, |−⟩, |+i⟩, |−i⟩`), the measurement bases (`Fin 3` per qubit, in the order
`X, Y, Z`) and the outcomes (`true = +1`, `false = −1`). -/
abbrev ShadowRecord (n : ℕ) := (Fin n → Fin 6) × (Fin n → Fin 3) × (Fin n → Bool)

/-- The Pauli letter (`1 = X, 2 = Y, 3 = Z`) whose eigenstate is input choice `s`:
`|0⟩, |1⟩ ↦ Z`, `|±⟩ ↦ X`, `|±i⟩ ↦ Y`. -/
def inputLetter (s : Fin 6) : Fin 4 := ![3, 3, 1, 1, 2, 2] s

/-- The eigenvalue (`±1`) of input choice `s` for its letter. -/
def inputSign (s : Fin 6) : ℝ := ![1, -1, 1, -1, 1, -1] s

/-- The single-qubit Pauli eigenstate `|ψ⟩⟨ψ| = (I + σ·P)/2` of input choice `s`. -/
def inputState (s : Fin 6) : Op Bool :=
  (1 / 2 : ℂ) • (onePauli 0 + (inputSign s : ℂ) • onePauli (inputLetter s))

/-- The product input state `ρ_in = ⊗ᵢ |ψ_{sᵢ}⟩⟨ψ_{sᵢ}|`. -/
def productInput {n : ℕ} (s : Fin n → Fin 6) : Op (Qubits n) :=
  fun x y => ∏ i, inputState (s i) (x i) (y i)

/-- The Pauli letter of a measurement basis: `0 ↦ X (1)`, `1 ↦ Y (2)`, `2 ↦ Z (3)`. -/
def basisLetter (B : Fin 3) : Fin 4 := ![1, 2, 3] B

/-- The outcome value `oᵢ ∈ {±1}`. -/
def outcomeValue (o : Bool) : ℝ := if o then 1 else -1

/-- The projector `(I + o P_B)/2` onto outcome `o` of a measurement in basis `B`. -/
def outcomeProjector (B : Fin 3) (o : Bool) : Op Bool :=
  (1 / 2 : ℂ) • (onePauli 0 + (outcomeValue o : ℂ) • onePauli (basisLetter B))

/-- The product projector `⊗ᵢ (I + oᵢ P_{Bᵢ})/2` of the outcome string `o` in the bases `B`. -/
def measurementProjector {n : ℕ} (B : Fin n → Fin 3) (o : Fin n → Bool) : Op (Qubits n) :=
  fun x y => ∏ i, outcomeProjector (B i) (o i) (x i) (y i)

/-- The probability of the record `(s, B, o)` in one experiment with evolution time `t` under the
generator `ℒ`: `6^{−n} 3^{−n} tr(Π_{B,o} e^{tℒ}(ρ_in(s)))` (uniform independent input choices and
bases, Born rule for the outcomes).

**Formalization Note** The real part of the Born trace is taken; for a Lindbladian the trace is
real and nonnegative and the masses sum to one. -/
def recordProb {n : ℕ} (ℒ : Super (Qubits n) (Qubits n)) (t : ℝ) (r : ShadowRecord n) : ℝ :=
  ((6 : ℝ) ^ n)⁻¹ * ((3 : ℝ) ^ n)⁻¹ *
    (measurementProjector r.2.1 r.2.2 * applySuper (evolution ℒ t) (productInput r.1)).trace.re

/-- The expectation `E[f(s)]` of a function of one record under `recordProb ℒ t`. -/
def shadowExpect {n : ℕ} (ℒ : Super (Qubits n) (Qubits n)) (t : ℝ) (f : ShadowRecord n → ℝ) :
    ℝ :=
  ∑ r : ShadowRecord n, recordProb ℒ t r * f r

/-- The single-shot PTM estimator of Eq. (8) (p. 20):
`R̂_vw = Ĉ_in(w) · Ĉ_out(v)`, `Ĉ_in(w) = 3^{wt(w)} tr(P_w ρ_in)`,
`Ĉ_out(v) = Π_{i ∈ supp(v)} 3 oᵢ 1[Bᵢ = (P_v)ᵢ]`.

**Formalization Note** `tr(P_w ρ_in)` is real for the Hermitian `P_w, ρ_in`; its real part is
taken. -/
def Rhat {n : ℕ} (v w : Pauli n) (r : ShadowRecord n) : ℝ :=
  (3 : ℝ) ^ weight w * (pauliMatrix w * productInput r.1).trace.re *
    ∏ i ∈ support v, (3 * outcomeValue (r.2.2 i) * (if basisLetter (r.2.1 i) = v i then 1 else 0))

end LocalLindbladLearn


