-- Prove2me | Definitions.hex_a5.hex_cc.Def_DCPSim_Circuit
-- name    : DCPSim_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:07.667639+00:00
-- url     : https://prove2.me/theorems/a5cc4c79-2e95-5059-b2e1-622162a0990d
-- title:
--   3PP circuits with DCP corrections, ideal and noisy branch states; CNOT+T+H circuits
-- statement:
--   The circuit model of Theorem 7 on $n$ qubits.
--
--   * The initial state is $\bigotimes_{i\in P}|+\rangle\bigotimes_{i\notin P}|0\rangle$ for a set $P$ of qubits (all $|0\rangle$/$|+\rangle$ preparations made at the start).
--   * An operation is an elementary gate (Pauli, CNOT, $T$, $T^\dagger$), a measurement of $Z(v)$, a measurement of $X(m)$, or a correction: a function from the list of outcomes recorded so far to $D_n$. Gates and measured observables are fixed; only corrections depend on earlier outcomes.
--   * A record assigns an outcome $(-1)^{\mathrm{rec}(k)}$ to the $k$-th measurement. Along a record and for faults $F_0,F_1,\dots$ the unnormalized branch state is $\psi_0=F_0|\mathrm{init}\rangle$, $\psi_{t+1}=F_{t+1}O_t\psi_t$, where $O_t$ is the gate, the projector $(I+(-1)^{\mathrm{rec}(k)}P)/2$ of the $k$-th measurement, or the correction selected by the earlier outcomes. Its squared norm is the probability of the record prefix. The ideal run has all $F_t=I$; a noisy run has every $F_t\in D_n$; a branch is nonzero when its vector is nonzero.
--   * A CNOT+T+H circuit is a list of CNOT, $T$ and $H$ gates; $h$ is its number of Hadamards (Section VIII).
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Definition 6, p. 6; Section VI B and Theorem 7, pp. 16-19; Section VIII, p. 22

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups

namespace DCPSim

/-!
# 3PP circuits with DCP corrections, ideal and noisy branches; CNOT+T+H circuits

arXiv:2610.06811v1, Definition 6 (p. 6), Section VI B and Theorem 7 (pp. 18–19), Section VIII
(p. 22).

A circuit on `n` qubits starts from the product state `⊗_{i ∈ P}|+⟩ ⊗_{i ∉ P}|0⟩` (all
`|0⟩`/`|+⟩` preparations are made at the start) and is a list of operations `CircOp n`:
an elementary gate (Pauli, `CNOT`, `T`, `T^†`), a measurement of `Z(v)`, a measurement of
`X(m)`, or a correction `C : (outcomes so far) → D_n`. Gates and measured observables are fixed
in advance; only corrections depend on earlier outcomes.

A measurement record is `rec : ℕ → 𝔽₂`, `rec k` being the outcome `(−1)^{rec k}` of the `k`-th
measurement (counting from `0`); only its first entries are read.
`runState P ops F rec t` is the unnormalized state after the first `t` operations along `rec`,
with the fault `F t` applied before operation `t` (and `F t` after the last one):
`ψ₀ = F 0 · |init⟩`, `ψ_{t+1} = F (t+1) · O_t(ψ_t)`, where `O_t` is the gate, the projector
`(I + (−1)^{rec k} P)/2` of the `k`-th measurement, or the correction selected by the outcomes
so far. Its squared norm is the probability of the record prefix (the gates are unitary). The
ideal run is `F = 1`; a noisy run has every `F t ∈ D_n`. A branch is nonzero when this vector
is nonzero.

`CTHGate n`: the gates `CNOT`, `T`, `H` of a CNOT+T+H circuit (Section VIII);
`cthHadamards gs` counts the Hadamards.
-/

variable {n : ℕ}

/-- An operation of a 3PP circuit with outcome-dependent DCP corrections. -/
inductive CircOp (n : ℕ) where
  /-- An elementary gate (Pauli, `CNOT`, `T` or `T^†`). -/
  | gate (g : ElemGate n)
  /-- A measurement of `Z(v)`. -/
  | measZ (v : Bits n)
  /-- A measurement of `X(m)`. -/
  | measX (m : Bits n)
  /-- A DCP correction chosen from the outcomes recorded so far. -/
  | corr (C : List (ZMod 2) → ↥(DCPGroup n))

/-- Whether an operation is a measurement. -/
def CircOp.isMeas : CircOp n → Bool
  | .measZ _ => true
  | .measX _ => true
  | _ => false

/-- The number of measurements among the first `t` operations. -/
def measCount (ops : List (CircOp n)) (t : ℕ) : ℕ := ((ops.take t).filter CircOp.isMeas).length

/-- The action of one operation, given the outcomes so far and the outcome of this step. -/
noncomputable def stepOp (op : CircOp n) (past : List (ZMod 2)) (b : ZMod 2)
    (ψ : Bits n → ℂ) : Bits n → ℂ :=
  match op with
  | .gate g => g.mat.mulVec ψ
  | .measZ v => (pauliProj (Zs v) b).mulVec ψ
  | .measX m => (pauliProj (Xs m) b).mulVec ψ
  | .corr C => ((C past : (Mat n)ˣ) : Mat n).mulVec ψ

/-- The unnormalized state after the first `t` operations along the record `rec`, with faults
`F` (`F t` applied before operation `t`). -/
noncomputable def runState (P : Finset (Fin n)) (ops : List (CircOp n)) (F : ℕ → Mat n)
    (rec : ℕ → ZMod 2) : ℕ → Bits n → ℂ
  | 0 => (F 0).mulVec (plusZeroState P)
  | t + 1 =>
    (F (t + 1)).mulVec
      (match ops[t]? with
        | some op => stepOp op ((List.range (measCount ops t)).map rec) (rec (measCount ops t))
            (runState P ops F rec t)
        | none => runState P ops F rec t)

/-- The ideal (fault-free) unnormalized branch state. -/
noncomputable def idealState (P : Finset (Fin n)) (ops : List (CircOp n)) (rec : ℕ → ZMod 2)
    (t : ℕ) : Bits n → ℂ :=
  runState P ops (fun _ => 1) rec t

/-- Gates of a CNOT+T+H circuit. -/
inductive CTHGate (n : ℕ) where
  | cnot (c t : Fin n) (h : c ≠ t)
  | T (j : Fin n)
  | H (j : Fin n)

/-- The matrix of a CNOT, `T` or `H` gate. -/
noncomputable def CTHGate.mat : CTHGate n → Mat n
  | .cnot c t _ => CNOT c t
  | .T j => Tq j
  | .H j => Hq j

/-- Whether a gate is a Hadamard. -/
def CTHGate.isH : CTHGate n → Bool
  | .H _ => true
  | _ => false

/-- The number `h` of Hadamard gates of a CNOT+T+H circuit. -/
def cthHadamards (gs : List (CTHGate n)) : ℕ := (gs.filter CTHGate.isH).length

end DCPSim


