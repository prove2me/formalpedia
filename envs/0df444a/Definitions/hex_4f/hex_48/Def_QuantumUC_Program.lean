-- Prove2me | Definitions.hex_4f.hex_48.Def_QuantumUC_Program
-- name    : QuantumUC_Program
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:02.532388+00:00
-- url     : https://prove2.me/theorems/4f487727-e976-566e-a690-fe2250a53cf0
-- title:
--   Classical programs as machines and the BB84 basis change
-- statement:
--   `progOp self step` is the classical machine that, when activated, measures its registers, decodes its state (a tuple of bitstrings; $\varepsilon$ is the initial state) and the incoming message $(id_{sender},self,m)$, runs the randomized program `step` (which also sees the measured content of $H_{quant}$) and writes the new state, the outgoing message $(self,id_{rcpt},m')$ (or $\varepsilon$) and a classical content of $H_{quant}$. The functionalities of Section 2.1 ("described in terms of the messages sent and received", p. 13) and the classical parts of Figure 4 are written this way.
--
--   `hadU sel` applies, controlled by the machine state, $\bigotimes_iH^{\theta_i}$ ($\times\mapsto$ Hadamard, $+\mapsto$ identity) to an $|\theta|$-bit content of $H_{quant}$: it prepares $|x\rangle_\theta$ from $|x\rangle$ ($|0\rangle_\times=(|0\rangle+|1\rangle)/\sqrt2$, $|1\rangle_\times=(|0\rangle-|1\rangle)/\sqrt2$, p. 10), and followed by a computational-basis measurement it measures in the bases $\theta$. `silentOp` never sends anything.
-- source:
--   arXiv:0910.2912v1, Section 2.1, p. 13; Section 3, p. 17; Section 1.7, p. 10

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network

set_option autoImplicit false

noncomputable section
open Classical

/-!
# Classical programs as machines, and the BB84 basis change

Unruh, arXiv:0910.2912v1. The functionalities of Section 2.1 ("All these functionalities are
classical, we therefore do not explicitly describe when the registers `H_class` and `H_quant` are
measured/initialized but instead describe the functionality in terms of the messages sent and
received", p. 13) and the classical parts of the protocol of Figure 4 are written as classical
programs; `progOp` turns a program into a classical machine (p. 17).

* `progOp self step`: on activation, measure `H_state ⊗ H_class ⊗ H_quant`; decode the state (a
  tuple of bitstrings; `ε` is the empty tuple, the initial state) and the incoming message
  `(id_sender, self, m)`; run the randomized `step k state id_sender m q` (`q` = measured content of
  `H_quant`); write the new state, the outgoing message `(self, id_rcpt', m')` (or `ε` if the program
  sends nothing) and the new classical content of `H_quant`.
* `hadU sel`: the unitary applying, controlled by the machine state `s`, the basis change
  `⊗_i H^{θ_i}` (`θ_i = ×` ↦ Hadamard, `θ_i = +` ↦ identity) to `H_quant` when `sel s = some θ`
  and `H_quant` holds a string of length `|θ|`; it maps `|x⟩` to the BB84 state `|x⟩_θ` of p. 10
  (`|0⟩_× = (|0⟩+|1⟩)/√2`, `|1⟩_× = (|0⟩−|1⟩)/√2`), and measuring after it is the measurement in the
  bases `θ`.
-/

namespace QuantumUC

/-- The result of one activation of a classical program: the new state (a tuple of bitstrings),
the outgoing message `(id_rcpt, m)` if any, and the classical content written to `H_quant`. -/
structure ProgOut where
  /-- New state. -/
  state : List Str
  /-- Outgoing message `(id_rcpt, m)`, or `none` (send nothing). -/
  out : Option (Str × Str)
  /-- Classical content of `H_quant`. -/
  quant : Str

/-- State encoding: the tuple `l` is stored as `1 · tup l` (never `ε`). -/
def encState (l : List Str) : Str := true :: tup l

/-- State decoding: `ε` (the initial state) is the empty tuple. -/
def decState (s : Str) : List Str :=
  match s with
  | true :: rest => (untup rest).getD []
  | _ => []

/-- The content of `H_class` written by the machine `self`. -/
def outStr (self : Str) : Option (Str × Str) → Str
  | some (r, m) => msg self r m
  | none => []

/-- The classical machine running the program `step` with identity `self`. -/
def progOp (self : Str) (step : ℕ → List Str → Str → Str → Str → PMF ProgOut) : MachineOp :=
  fun k => classicalSuperop (fun x : Idx3 =>
    match parseMsg x.2.1 with
    | some (snd, _, m) =>
        (step k (decState x.1) snd m x.2.2).map
          (fun o => (encState o.state, outStr self o.out, o.quant))
    | none => PMF.pure (x.1, [], []))

/-- Deterministic program result. -/
def ret (st : List Str) (out : Option (Str × Str)) (q : Str := []) : PMF ProgOut :=
  PMF.pure ⟨st, out, q⟩

/-- A uniformly random bitstring of length `n`. -/
def uniformStr (n : ℕ) : PMF Str := (PMF.uniformOfFintype (Fin n → Bool)).map List.ofFn

/-- Entry `⟨q| ⊗_i H^{θ_i} |q'⟩` (both of length `|θ|`; `θ_i = true` means `×`). -/
def hadEntry (θ q q' : Str) : ℂ :=
  if q.length = θ.length ∧ q'.length = θ.length then
    ∏ i : Fin θ.length,
      (if θ.getD i.val false then
        (if q.getD i.val false && q'.getD i.val false then -1 else 1) / (Real.sqrt 2 : ℂ)
       else (if q.getD i.val false = q'.getD i.val false then 1 else 0))
  else 0

/-- The state-controlled BB84 basis change on `H_quant` (a unitary on `H_state ⊗ H_class ⊗
H_quant`, block diagonal in the state and class labels and in the length of the quant content). -/
def hadU (sel : Str → Option Str) : Matrix Idx3 Idx3 ℂ := fun x y =>
  if x.1 = y.1 ∧ x.2.1 = y.2.1 then
    match sel x.1 with
    | some θ =>
        if y.2.2.length = θ.length then hadEntry θ x.2.2 y.2.2
        else (if x.2.2 = y.2.2 then 1 else 0)
    | none => if x.2.2 = y.2.2 then 1 else 0
  else 0

/-- A machine that never sends anything (`H_class := ε`); it behaves like an absent machine. -/
def silentOp : MachineOp := fun _ => classRewrite (fun _ => [])

end QuantumUC


