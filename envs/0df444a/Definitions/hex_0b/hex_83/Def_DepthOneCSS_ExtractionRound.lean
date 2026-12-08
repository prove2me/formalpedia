-- Prove2me | Definitions.hex_0b.hex_83.Def_DepthOneCSS_ExtractionRound
-- name    : DepthOneCSS_ExtractionRound
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:13:30.842892+00:00
-- url     : https://prove2.me/theorems/0b8346a9-c57c-512f-b4d8-ed973c7898c0
-- title:
--   The syndrome-extraction round of $Q_{37}$ (Table IV, Fig. 5), its fault model and the circuit distance $d_{\mathrm{circ}}$
-- statement:
--   88 qubits: 37 data, one ancilla per check ($X1$–$X18$, $Z1$–$Z18$), 15 flags. The round: every ancilla and flag reset at the start (Z-check ancilla $|0\rangle$, X-check ancilla $|+\rangle$, Z-check flags $|+\rangle$, X-check flags $|0\rangle$); 192 CNOTs in 12 layers (data CNOTs $q\to a$ for Z checks, $a\to q$ for X checks, flag CNOTs $f\to a$ resp. $a\to f$), the layer of each CNOT transcribed from Figure 5; all ancillas and flags measured at the end. Faults: a nonidentity Pauli after a reset, after a CNOT (on its two qubits), or on a qubit idle in a layer, or a flipped outcome. Faults propagate as a binary Pauli frame (CNOT: $x_t\mathrel{+}=x_c$, $z_c\mathrel{+}=z_t$); an outcome flips when the frame anticommutes with the measured observable. With ideal encoding (zero data frame) and an ideal final readout, a fault set of an $R$-round memory experiment is undetected when every ancilla and flag outcome is unflipped and the final data frame has zero syndrome on every check; it flips a logical observable when the final frame anticommutes with $\bar Z$ or $\bar X$. $d_{\mathrm{circ}}(R)$ is the least number of faults of an undetected, logical-flipping set ($\infty$ if none).
--
--   **Formalization Note** Encoding notes: qubits are finite types; a set of qubits is its indicator vector in 𝔽₂^qubits; distances are ℕ∞-valued with ∞ for an empty minimum.
-- source:
--   Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Appendix C 1 p. 21; Table IV p. 22; Fig. 5 p. 23

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

/-!
The syndrome-extraction round of `Q37` and its circuit distance (Dua, Holmes, Gullans, Albert,
arXiv:2610.06730v1, Appendix C 1, p. 21; Table IV, p. 22; Fig. 5, p. 23).

One round measures all 36 checks of Table IV, each with one ancilla, with 15 flags, in 12 CNOT
layers. A Z check prepares its ancilla in `|0⟩`, applies `CNOT(q → a)` for its data qubits and
measures `Z`; its flags start in `|+⟩`, couple by `CNOT(f → a)` and are measured in `X`. An X
check is the same with X and Z exchanged (ancilla `|+⟩`, `CNOT(a → q)`, flags `|0⟩` coupled by
`CNOT(a → f)`, measured in `Z`). The layer of every CNOT is transcribed from Figure 5 (from the
vector drawing of the PDF; the per-check CNOT orders agree with Table IV and the flag positions
with its flag intervals).

Faults are Pauli errors (or outcome flips) at the fault locations, propagated through the
Clifford round as a binary Pauli frame `(x, z)` per qubit; a detector or observable flips when
the frame anticommutes with it. With ideal encoding (the data frame starts at `0`) and an ideal
final readout of all checks and of the logical, a fault set is undetected exactly when every
ancilla and flag outcome of every round is unflipped and the final data frame has zero syndrome.
-/

namespace DepthOneCSS

open Finset

/-- The 88 qubits of the round: 37 data qubits, the ancillas of the X checks `X1`–`X18` and of
the Z checks `Z1`–`Z18` (Table IV order), and 15 flags. Flags `0`–`9` belong to the Z checks
`Z6, Z8, Z9, Z10, Z12, Z14, Z15, Z16, Z17, Z18`, flags `10`–`14` to `X15, X16, X17, X17, X18`
(Figure 5, top to bottom). -/
inductive RQ
  | data (k : Fin 37)
  | xa (c : Fin 18)
  | za (c : Fin 18)
  | fl (f : Fin 15)
  deriving DecidableEq

/-- A one-qubit Pauli frame entry `(x, z)`. -/
abbrev P1 := ZMod 2 × ZMod 2

/-- A Pauli frame on the 88 qubits. -/
abbrev Frame := RQ → P1

/-- The CNOTs of one round, `(layer, control, target)` with layers `1, …, 12`, transcribed from
Figure 5 (192 CNOTs: 162 data CNOTs and 30 flag CNOTs). -/
def roundSchedule : List (ℕ × RQ × RQ) :=
[
    (1, RQ.data 22, RQ.za 3), (1, RQ.xa 11, RQ.data 29), (1, RQ.data 26, RQ.za 10), (1, RQ.xa 16, RQ.data 31),
    (1, RQ.data 30, RQ.za 13), (1, RQ.xa 1, RQ.data 32), (1, RQ.data 25, RQ.za 14), (1, RQ.xa 14, RQ.data 33),
    (1, RQ.data 9, RQ.za 16), (1, RQ.xa 17, RQ.data 12), (1, RQ.xa 15, RQ.data 2), (1, RQ.xa 12, RQ.data 6),
    (1, RQ.xa 13, RQ.data 8), (1, RQ.xa 7, RQ.data 16), (1, RQ.xa 0, RQ.data 18), (1, RQ.xa 6, RQ.data 21),
    (1, RQ.xa 4, RQ.data 36), (2, RQ.data 2, RQ.za 0), (2, RQ.xa 11, RQ.data 7), (2, RQ.xa 14, RQ.fl 10),
    (2, RQ.xa 15, RQ.fl 11), (2, RQ.xa 16, RQ.fl 12), (2, RQ.xa 17, RQ.fl 14), (2, RQ.data 19, RQ.za 3),
    (2, RQ.xa 12, RQ.data 22), (2, RQ.data 8, RQ.za 5), (2, RQ.xa 1, RQ.data 10), (2, RQ.data 25, RQ.za 6),
    (2, RQ.xa 8, RQ.data 26), (2, RQ.data 6, RQ.za 9), (2, RQ.xa 4, RQ.data 14), (2, RQ.data 18, RQ.za 10),
    (2, RQ.xa 13, RQ.data 30), (2, RQ.fl 5, RQ.za 13), (2, RQ.fl 6, RQ.za 14), (2, RQ.data 33, RQ.za 15),
    (2, RQ.fl 8, RQ.za 16), (2, RQ.data 31, RQ.za 17), (3, RQ.fl 0, RQ.za 5), (3, RQ.fl 3, RQ.za 9),
    (3, RQ.data 4, RQ.za 10), (3, RQ.xa 16, RQ.data 6), (3, RQ.data 26, RQ.za 12), (3, RQ.data 10, RQ.za 13),
    (3, RQ.xa 11, RQ.data 13), (3, RQ.data 29, RQ.za 14), (3, RQ.fl 7, RQ.za 15), (3, RQ.data 12, RQ.za 16),
    (3, RQ.xa 14, RQ.data 14), (3, RQ.fl 9, RQ.za 17), (3, RQ.xa 6, RQ.data 3), (3, RQ.xa 17, RQ.data 8),
    (3, RQ.xa 0, RQ.data 17), (3, RQ.xa 12, RQ.data 20), (3, RQ.xa 15, RQ.data 21), (4, RQ.data 24, RQ.za 9),
    (4, RQ.xa 16, RQ.data 26), (4, RQ.data 20, RQ.za 10), (4, RQ.data 6, RQ.za 11), (4, RQ.xa 15, RQ.data 11),
    (4, RQ.data 13, RQ.za 13), (4, RQ.xa 17, RQ.data 18), (4, RQ.data 8, RQ.za 15), (4, RQ.xa 12, RQ.data 19),
    (4, RQ.data 30, RQ.za 16), (4, RQ.data 36, RQ.za 17), (4, RQ.xa 6, RQ.data 0), (4, RQ.xa 5, RQ.data 2),
    (4, RQ.xa 14, RQ.data 4), (5, RQ.data 27, RQ.za 5), (5, RQ.xa 11, RQ.data 35), (5, RQ.xa 16, RQ.fl 13),
    (5, RQ.data 6, RQ.za 10), (5, RQ.xa 10, RQ.data 8), (5, RQ.fl 4, RQ.za 11), (5, RQ.data 0, RQ.za 14),
    (5, RQ.xa 14, RQ.data 5), (5, RQ.data 30, RQ.za 17), (5, RQ.xa 15, RQ.data 9), (5, RQ.xa 3, RQ.data 12),
    (5, RQ.xa 6, RQ.data 15), (5, RQ.xa 12, RQ.data 21), (5, RQ.xa 13, RQ.data 24), (5, RQ.xa 17, RQ.data 25),
    (6, RQ.data 19, RQ.za 4), (6, RQ.xa 13, RQ.data 23), (6, RQ.data 13, RQ.za 9), (6, RQ.xa 16, RQ.data 17),
    (6, RQ.data 15, RQ.za 11), (6, RQ.xa 8, RQ.data 25), (6, RQ.data 21, RQ.za 12), (6, RQ.xa 10, RQ.data 30),
    (6, RQ.data 24, RQ.za 14), (6, RQ.data 9, RQ.za 15), (6, RQ.xa 17, RQ.data 11), (6, RQ.xa 15, RQ.data 1),
    (6, RQ.xa 9, RQ.data 6), (6, RQ.xa 14, RQ.data 7), (7, RQ.data 4, RQ.za 6), (7, RQ.xa 16, RQ.data 13),
    (7, RQ.data 8, RQ.za 7), (7, RQ.xa 17, RQ.data 20), (7, RQ.data 26, RQ.za 8), (7, RQ.xa 12, RQ.data 28),
    (7, RQ.data 22, RQ.za 9), (7, RQ.xa 15, RQ.data 23), (7, RQ.data 25, RQ.za 12), (7, RQ.xa 14, RQ.data 32),
    (7, RQ.data 11, RQ.za 15), (7, RQ.xa 8, RQ.data 24), (7, RQ.data 7, RQ.za 17), (7, RQ.xa 13, RQ.data 35),
    (8, RQ.data 23, RQ.za 5), (8, RQ.xa 7, RQ.data 25), (8, RQ.data 5, RQ.za 6), (8, RQ.xa 13, RQ.data 13),
    (8, RQ.fl 1, RQ.za 7), (8, RQ.fl 2, RQ.za 8), (8, RQ.data 4, RQ.za 9), (8, RQ.xa 16, RQ.data 14),
    (8, RQ.data 24, RQ.za 11), (8, RQ.xa 10, RQ.data 31), (8, RQ.data 20, RQ.za 12), (8, RQ.xa 15, RQ.data 32),
    (8, RQ.data 7, RQ.za 13), (8, RQ.xa 14, RQ.data 18), (8, RQ.data 35, RQ.za 14), (9, RQ.data 1, RQ.za 0),
    (9, RQ.xa 7, RQ.data 5), (9, RQ.xa 14, RQ.fl 10), (9, RQ.xa 15, RQ.fl 11), (9, RQ.xa 16, RQ.fl 12),
    (9, RQ.data 15, RQ.za 1), (9, RQ.xa 5, RQ.data 20), (9, RQ.fl 0, RQ.za 5), (9, RQ.data 27, RQ.za 6),
    (9, RQ.xa 17, RQ.data 29), (9, RQ.data 31, RQ.za 7), (9, RQ.xa 2, RQ.data 33), (9, RQ.data 24, RQ.za 8),
    (9, RQ.fl 3, RQ.za 9), (9, RQ.fl 4, RQ.za 11), (9, RQ.data 0, RQ.za 12), (9, RQ.data 32, RQ.za 13),
    (9, RQ.fl 6, RQ.za 14), (9, RQ.data 7, RQ.za 15), (9, RQ.data 35, RQ.za 16), (10, RQ.data 5, RQ.za 2),
    (10, RQ.xa 14, RQ.data 16), (10, RQ.xa 17, RQ.fl 14), (10, RQ.data 28, RQ.za 4), (10, RQ.data 9, RQ.za 5),
    (10, RQ.xa 16, RQ.data 20), (10, RQ.data 29, RQ.za 7), (10, RQ.data 30, RQ.za 8), (10, RQ.data 7, RQ.za 9),
    (10, RQ.xa 9, RQ.data 27), (10, RQ.data 17, RQ.za 10), (10, RQ.data 23, RQ.za 11), (10, RQ.data 1, RQ.za 12),
    (10, RQ.fl 5, RQ.za 13), (10, RQ.data 15, RQ.za 14), (10, RQ.fl 7, RQ.za 15), (10, RQ.data 34, RQ.za 16),
    (10, RQ.data 14, RQ.za 17), (11, RQ.data 3, RQ.za 1), (11, RQ.xa 9, RQ.data 4), (11, RQ.xa 16, RQ.fl 13),
    (11, RQ.fl 1, RQ.za 7), (11, RQ.fl 2, RQ.za 8), (11, RQ.data 26, RQ.za 11), (11, RQ.xa 17, RQ.data 27),
    (11, RQ.data 9, RQ.za 13), (11, RQ.xa 5, RQ.data 17), (11, RQ.data 35, RQ.za 15), (11, RQ.fl 8, RQ.za 16),
    (11, RQ.fl 9, RQ.za 17), (11, RQ.xa 7, RQ.data 0), (11, RQ.xa 15, RQ.data 34), (12, RQ.data 16, RQ.za 2),
    (12, RQ.xa 9, RQ.data 23), (12, RQ.data 13, RQ.za 7), (12, RQ.xa 3, RQ.data 34), (12, RQ.data 31, RQ.za 8),
    (12, RQ.data 21, RQ.za 11), (12, RQ.data 29, RQ.za 16), (12, RQ.data 35, RQ.za 17), (12, RQ.xa 5, RQ.data 1),
    (12, RQ.xa 8, RQ.data 4), (12, RQ.xa 10, RQ.data 9), (12, RQ.xa 16, RQ.data 10), (12, RQ.xa 2, RQ.data 11)]

/-- Pauli-frame propagation through `CNOT(c → t)`: `x_t += x_c`, `z_c += z_t`. -/
def applyCNOT (c t : RQ) (f : Frame) : Frame := fun q =>
  if q = t then ((f t).1 + (f c).1, (f t).2)
  else if q = c then ((f c).1, (f c).2 + (f t).2) else f q

/-- Apply the CNOTs of layer `t` (they act on disjoint qubits). -/
def layerStep (t : ℕ) (f : Frame) : Frame :=
  (roundSchedule.filter fun e => e.1 = t).foldl (fun f e => applyCNOT e.2.1 e.2.2 f) f

/-- Qubit `q` takes part in no CNOT of layer `t` (an idle location). -/
def IsIdleIn (t : ℕ) (q : RQ) : Prop :=
  ∀ e ∈ roundSchedule, e.1 = t → e.2.1 ≠ q ∧ e.2.2 ≠ q

/-- Ancillas and flags (reset at the start and measured at the end of every round). -/
def IsAncOrFlag : RQ → Prop
  | RQ.data _ => False
  | _ => True

/-- A fault of a memory experiment of `R` rounds (rounds `0, …, R-1`): a nonidentity Pauli after
the reset of an ancilla or flag, a Pauli on the two qubits after a CNOT, a Pauli on an idle qubit
after a CNOT layer, or a flip of a measurement outcome. -/
inductive Fault (R : ℕ)
  | reset (r : Fin R) (q : RQ) (p : P1)
  | cnot (r : Fin R) (k : Fin roundSchedule.length) (pc pt : P1)
  | idle (r : Fin R) (t : Fin 12) (q : RQ) (p : P1)
  | meas (r : Fin R) (q : RQ)
  deriving DecidableEq

/-- A genuine fault: nonidentity, at an existing location. -/
def Fault.IsValid {R : ℕ} : Fault R → Prop
  | Fault.reset _ q p => IsAncOrFlag q ∧ p ≠ 0
  | Fault.cnot _ _ pc pt => (pc, pt) ≠ 0
  | Fault.idle _ t q p => IsIdleIn (t.val + 1) q ∧ p ≠ 0
  | Fault.meas _ q => IsAncOrFlag q

variable {R : ℕ}

/-- The Pauli inserted right after the reset of qubit `q` in round `r`. -/
def resetInj (Fs : Finset (Fault R)) (r : ℕ) (q : RQ) : P1 :=
  ∑ f ∈ Fs, match f with
    | Fault.reset r' q' p => if r'.val = r ∧ q' = q then p else 0
    | _ => 0

/-- The Paulis inserted right after CNOT layer `t + 1` of round `r` (after its CNOTs and on its
idle qubits). -/
def layerInj (Fs : Finset (Fault R)) (r : ℕ) (t : Fin 12) : Frame := fun q =>
  ∑ f ∈ Fs, match f with
    | Fault.cnot r' k pc pt =>
        if r'.val = r ∧ (roundSchedule.get k).1 = t.val + 1 then
          (if (roundSchedule.get k).2.1 = q then pc else 0) +
            (if (roundSchedule.get k).2.2 = q then pt else 0)
        else 0
    | Fault.idle r' t' q' p => if r'.val = r ∧ t' = t ∧ q' = q then p else 0
    | _ => 0

/-- The outcome flips inserted at the measurement of `q` in round `r`. -/
def measInj (Fs : Finset (Fault R)) (r : ℕ) (q : RQ) : ZMod 2 :=
  ∑ f ∈ Fs, match f with
    | Fault.meas r' q' => if r'.val = r ∧ q' = q then 1 else 0
    | _ => 0

/-- The frame at the end of round `r` (after layer 12), given the data frame `d` entering it:
ancillas and flags start with only their reset faults. -/
def roundFrame (Fs : Finset (Fault R)) (r : ℕ) (d : Fin 37 → P1) : Frame :=
  (List.finRange 12).foldl (fun f t => layerStep (t.val + 1) f + layerInj Fs r t)
    (fun q => match q with
      | RQ.data k => d k
      | q => resetInj Fs r q)

/-- The data frame entering round `r` (ideal encoding: zero before round `0`). -/
def dataFrame (Fs : Finset (Fault R)) : ℕ → (Fin 37 → P1)
  | 0 => 0
  | r + 1 => fun k => roundFrame Fs r (dataFrame Fs r) (RQ.data k)

/-- The flip of the measurement outcome of ancilla or flag `q` in round `r`: X-check ancillas and
Z-check flags are measured in `X` (flipped by `z`), Z-check ancillas and X-check flags in `Z`
(flipped by `x`). -/
def outcomeFlip (Fs : Finset (Fault R)) (r : ℕ) (q : RQ) : ZMod 2 :=
  let e := roundFrame Fs r (dataFrame Fs r) q
  measInj Fs r q +
    match q with
    | RQ.xa _ => e.2
    | RQ.za _ => e.1
    | RQ.fl f => if f.val < 10 then e.2 else e.1
    | RQ.data _ => 0

/-- No detector flips: every ancilla and flag outcome of rounds `0, …, R-1` is unflipped (so all
consecutive comparisons and all flag detectors vanish), and the ideal final readout finds zero
syndrome on every check of Table IV. -/
def IsUndetected (Fs : Finset (Fault R)) : Prop :=
  (∀ r < R, ∀ q, IsAncOrFlag q → outcomeFlip Fs r q = 0) ∧
    (∀ c ∈ q37XChecks, ∑ k : Fin 37, (lab c : BVec (Fin 37)) k * (dataFrame Fs R k).2 = 0) ∧
    (∀ c ∈ q37ZChecks, ∑ k : Fin 37, (lab c : BVec (Fin 37)) k * (dataFrame Fs R k).1 = 0)

/-- The ideal final readout of a logical observable flips: the final data frame anticommutes
with `Z̄` or with `X̄` of Eq. (B3). -/
def FlipsLogical (Fs : Finset (Fault R)) : Prop :=
  (∑ k : Fin 37, q37Zbar k * (dataFrame Fs R k).1 = 1) ∨
    (∑ k : Fin 37, q37Xbar k * (dataFrame Fs R k).2 = 1)

/-- The circuit distance `d_circ` of `R` rounds: the fewest faults that flip a logical observable
without flipping any detector (`⊤` if no fault set does). -/
noncomputable def circuitDistance (R : ℕ) : ℕ∞ :=
  ⨅ Fs ∈ {Fs : Finset (Fault R) | (∀ f ∈ Fs, f.IsValid) ∧ IsUndetected Fs ∧ FlipsLogical Fs},
    (Fs.card : ℕ∞)

end DepthOneCSS


