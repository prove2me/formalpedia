-- Prove2me | Definitions.hex_45.hex_a0.Def_QLSSimOpt_Compile
-- name    : QLSSimOpt_Compile
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:11.250429+00:00
-- url     : https://prove2.me/theorems/45a0a415-09fc-5d53-a093-e68cca98b81f
-- title:
--   Real finite compilations of the preparation transducer: controlled S°, controlled oracle-layer calls, real clock and control gates (§4.4, Appendix A, pp. 19–20, 32–33)
-- statement:
--   The circuit class of `ImplementTransducer(S; κ, ŝ)` (p. 11, Lemma 4.9 p. 20, Lemma A.1 and Proposition A.2 pp. 32–33). The circuits act on $A\otimes GD$ with $A=SBTE$: label register $S$ (eight labels), signal register $B$ (zero state $b_0$), and $t$ clock and ancilla qubits $TE$. A circuit (`CompCircuit t`) is a list of steps:
--   * `work c`: $S^\circ=S^\circ_{SB}\otimes I_{GD}$, controlled on a $TE$ wire $c$ (or unconditional);
--   * `callUH c`: the $U_H$ part $(|2\rangle\langle2|+|3\rangle\langle3|)_S\otimes U_H$ of $\mathcal O$, controlled on $c$;
--   * `callRe c`: the $R_e$ part $|4\rangle\langle4|_S\otimes I_B\otimes R_e$ of $\mathcal O$, controlled on $c$;
--   * `teGate w R`: a real orthogonal two-qubit gate on $TE$ wires, which may depend on the label (a real clock or control gate, possibly label-conditioned).
--
--   `numWork`, `numUH`, `numRe`, `numTEGates` count the steps of each kind; `zeroA t b₀ v` is $|0\rangle_A\otimes v$, `projZeroA` is $(\langle0|_A\otimes I_{GD})$, and `ReturnsAncilla tT tE M` says that $M$ maps every vector whose last $t_E$ wires (the ancilla register $E$) are $|0\rangle$ to such a vector.
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 4.9 and Appendix A, p. 19-20, 32-33

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

/-!
# Real finite compilations of the preparation transducer

Gao, Ji and Liu, arXiv:2609.33686v1, §4.4 (Lemma 4.9, pp. 19–20) and Appendix A (Lemma A.1,
Proposition A.2, pp. 32–33).

`ImplementTransducer(S; κ, ŝ)` interleaves controlled applications of the work unitary `S°` with
controlled calls to the two oracle parts of `S` (`U_H` on labels `2, 3`, `R_e` on label `4`) and real
clock and control gates (p. 11, p. 20, Lemma A.1). The circuits considered here act on
`A ⊗ GD` with `A = S B T E`: the label register `S` (`Fin 8`), the signal register `B` (basis `β`,
zero `b₀`), and the clock and ancilla registers `T E`, together `t` qubits (`TE`, wires `Fin t`);
`GD` has basis `γ`. A circuit is a list of steps of four kinds:
* `work c` — `S° = S°_{SB} ⊗ I_{GD}` controlled on the `TE` wire `c` (or unconditional);
* `callUH c` — the `U_H` part `(|2⟩⟨2| + |3⟩⟨3|)_S ⊗ U_H` of `𝒪`, controlled on `c`;
* `callRe c` — the `R_e` part `|4⟩⟨4|_S ⊗ I_B ⊗ R_e` of `𝒪`, controlled on `c`;
* `teGate w R` — a real orthogonal two-qubit gate on the `TE` wires `w`, which may depend on the
  label `S` (a real clock or control gate, possibly label-conditioned).
This is the class of "real finite implementations" of Lemma 4.9; Proposition A.2 asserts that one of
its members, with the stated budgets, approximates the transduction action.
-/

set_option autoImplicit false

namespace QLSSimOpt

open QAlgorithms Matrix

/-- One step of a compiled preparation circuit with `t` clock and ancilla qubits. -/
inductive CompStep (t : ℕ) : Type
  | work (ctrl : Option (Fin t))
  | callUH (ctrl : Option (Fin t))
  | callRe (ctrl : Option (Fin t))
  | teGate (w : Fin 2 ↪ Fin t) (R : Fin 8 → Matrix (Qubits 2) (Qubits 2) ℝ)
      (hR : ∀ s, R s ∈ Matrix.orthogonalGroup (Qubits 2) ℝ)

namespace CompStep

variable {t : ℕ} {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Whether a step controlled by `ctrl` is active on the `TE` basis state `τ`. -/
def active (ctrl : Option (Fin t)) (τ : Qubits t) : Bool :=
  match ctrl with
  | none => true
  | some c => τ c

/-- The matrix of a step on `((S × B) × TE) × GD`, given the work unitary `Swork = S°_{SB}`, the
oracle `U_H` on `B ⊗ GD` and the reflection `R_e` on `GD`. -/
noncomputable def mat (Swork : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) (UH : Matrix (β × γ) (β × γ) ℂ)
    (Re : Matrix γ γ ℂ) :
    CompStep t → Matrix (((Fin 8 × β) × Qubits t) × γ) (((Fin 8 × β) × Qubits t) × γ) ℂ
  | work c => Matrix.of fun p q =>
      if p.1.2 = q.1.2 ∧ p.2 = q.2 then
        (if active c p.1.2 then Swork p.1.1 q.1.1
          else (1 : Matrix (Fin 8 × β) (Fin 8 × β) ℂ) p.1.1 q.1.1)
      else 0
  | callUH c => Matrix.of fun p q =>
      if p.1.2 = q.1.2 ∧ p.1.1.1 = q.1.1.1 then
        (if active c p.1.2 ∧ (p.1.1.1 = 2 ∨ p.1.1.1 = 3) then UH (p.1.1.2, p.2) (q.1.1.2, q.2)
          else (1 : Matrix (β × γ) (β × γ) ℂ) (p.1.1.2, p.2) (q.1.1.2, q.2))
      else 0
  | callRe c => Matrix.of fun p q =>
      if p.1.2 = q.1.2 ∧ p.1.1.1 = q.1.1.1 ∧ p.1.1.2 = q.1.1.2 then
        (if active c p.1.2 ∧ p.1.1.1 = 4 then Re p.2 q.2 else (1 : Matrix γ γ ℂ) p.2 q.2)
      else 0
  | teGate w R _ => Matrix.of fun p q =>
      if p.1.1 = q.1.1 ∧ p.2 = q.2 then
        applyOn w ((R p.1.1.1).map (fun x : ℝ => (x : ℂ))) p.1.2 q.1.2
      else 0

end CompStep

/-- A compiled preparation circuit: a list of steps, applied first to last. -/
abbrev CompCircuit (t : ℕ) := List (CompStep t)

namespace CompCircuit

variable {t : ℕ} {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The unitary of a compiled circuit. -/
noncomputable def mat (c : CompCircuit t) (Swork : Matrix (Fin 8 × β) (Fin 8 × β) ℂ)
    (UH : Matrix (β × γ) (β × γ) ℂ) (Re : Matrix γ γ ℂ) :
    Matrix (((Fin 8 × β) × Qubits t) × γ) (((Fin 8 × β) × Qubits t) × γ) ℂ :=
  ((c.map fun s => s.mat Swork UH Re).reverse).prod

/-- Number of (controlled) applications of the work unitary `S°`. -/
def numWork (c : CompCircuit t) : ℕ :=
  (c.filter fun s => match s with | .work _ => true | _ => false).length

/-- Number of (controlled) calls to `U_H`. -/
def numUH (c : CompCircuit t) : ℕ :=
  (c.filter fun s => match s with | .callUH _ => true | _ => false).length

/-- Number of (controlled) calls to `R_e`. -/
def numRe (c : CompCircuit t) : ℕ :=
  (c.filter fun s => match s with | .callRe _ => true | _ => false).length

/-- Number of real clock and control gates. -/
def numTEGates (c : CompCircuit t) : ℕ :=
  (c.filter fun s => match s with | .teGate .. => true | _ => false).length

end CompCircuit

variable {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- `|0⟩_A ⊗ v` with `|0⟩_A = |0⟩_S|b₀⟩_B|0⟩_{TE}`. -/
noncomputable def zeroA (t : ℕ) (b₀ : β) (v : EuclideanSpace ℂ γ) :
    EuclideanSpace ℂ (((Fin 8 × β) × Qubits t) × γ) :=
  WithLp.toLp 2 fun p => if p.1 = ((0, b₀), zeroBits t) then v p.2 else 0

/-- `(⟨0|_A ⊗ I_GD) Ψ`. -/
noncomputable def projZeroA (t : ℕ) (b₀ : β)
    (Ψ : EuclideanSpace ℂ (((Fin 8 × β) × Qubits t) × γ)) : EuclideanSpace ℂ γ :=
  WithLp.toLp 2 fun g => Ψ (((0, b₀), zeroBits t), g)

/-- The last `tE` of the `t = tT + tE` `TE` wires form the ancilla register `E`; `M` returns them to
`|0⟩`: it maps every vector with `E = 0` to a vector with `E = 0`. -/
def ReturnsAncilla (tT tE : ℕ)
    (M : Matrix (((Fin 8 × β) × Qubits (tT + tE)) × γ) (((Fin 8 × β) × Qubits (tT + tE)) × γ) ℂ) :
    Prop :=
  ∀ v : EuclideanSpace ℂ (((Fin 8 × β) × Qubits (tT + tE)) × γ),
    (∀ p, (∃ j : Fin tE, p.1.2 (Fin.natAdd tT j) = true) → v p = 0) →
      ∀ p, (∃ j : Fin tE, p.1.2 (Fin.natAdd tT j) = true) → act M v p = 0

end QLSSimOpt


