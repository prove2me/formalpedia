-- Prove2me | Definitions.hex_ad.hex_0d.Def_QuantumUC_Functionalities
-- name    : QuantumUC_Functionalities
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:21.630175+00:00
-- url     : https://prove2.me/theorems/ad0d874c-ad90-5451-a6c7-0d05d0a38783
-- title:
--   Definitions 7, 8, 9, 30: $F_{COM}$, $F_{OT}$, $F_{ROT}$, $F_{AND}$; the footnote-12 interface; the $F_{COM}$-hybrid model
-- statement:
--   * **Definition 7** $F^{B\to A,\ell}_{COM}$ (`fcomOp`), as printed: on the first $(\texttt{commit},x)$ with $x\in\{0,1\}^{\ell(k)}$ from $B$ send `committed` to $A$; on `open` from $B$ send $(\texttt{open},x)$ to $A$.
--   * **Footnote-12 interface** (`ipsWrap P self core`): "Whenever the functionality gets an input, the adversary is informed about the length of that input. Whenever the functionality makes an output, the adversary is informed about the length of that output and may decide when this output is to be scheduled." The core is a reactive randomized function (state, sender, input) $\mapsto$ (state, list of outputs); the wrapper passes it the inputs of the parties $P$ and of the adversary, queues its outputs, sends the adversary $(\texttt{input},sender,|m|,[(j,recipient,|output_j|)])$, and delivers output $j$ when the adversary sends $(\texttt{deliver},j)$.
--   * **Non-trivial protocols** (`ipsFunc P self core`): for the corruption set $\emptyset$ the functionality is `ipsWrapFetch` — the footnote-12 interface in which a party $p\in P$ also obtains its first queued output by sending `fetch` — and for every other corruption set the bare footnote-12 interface `ipsWrap`; the core may depend on the corruption set.
--   * **Definitions 8, 9, 30** as `ipsFunc` functionalities: $F_{OT}$ (on $(s_0,s_1)\in(\{0,1\}^{\ell(k)})^2$ from $A$ and $c$ from $B$ output $s_c$ to $B$), $F_{ROT}$ (if $A$ is uncorrupted: on $c$ from $B$ output uniform $(s_0,s_1)$ to $A$ and $s_c$ to $B$; if $A$ is corrupted: as $F_{OT}$), $F_{AND}$ (on $a$ from Alice and $b$ from Bob output $a\cdot b$ to both). Bits are one-bit strings.
--   * `InComHybrid π`: every machine of $\pi$ that is not a party is an instance $F^{X\to Y,\ell'}_{COM}$ between parties of $\pi$.
--
--   **Formalization Note** Correction: printed $F_{ROT}$ and $F_{AND}$ send two messages in one activation, which no machine of the model can do, and printed $F_{OT}$ gives the simulator no notice of the receiver's input; the footnote-12 interface — the paper's convention for functionalities in Section 6 — repairs both (DISPROOF.md). $F_{COM}$ sends one message per activation and is kept as printed. Moderation: with the bare footnote-12 interface the adversary may withhold every output, so the protocol whose parties never act emulates every such functionality; outputs are therefore guaranteed when no party is corrupted (`ipsFunc`, non-trivial protocols as in [CLOS02]; DISPROOF.md §4).
-- source:
--   arXiv:0910.2912v1, Definitions 7-9, pp. 13-14; Definition 30, p. 28; footnote 12, p. 27

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security
import Definitions.hex_4f.hex_48.Def_QuantumUC_Program

set_option autoImplicit false

noncomputable section
open Classical

/-!
# Ideal functionalities: commitment, OT, randomized OT, AND; the footnote-12 interface

Unruh, arXiv:0910.2912v1, Definitions 7, 8, 9 (pp. 13-14), Definition 30 (p. 28), footnote 12
(p. 27).

* `fcomOp` — **Definition 7**, `F_COM^{B→A,ℓ}`, as printed: on the first `(commit, x)` with
  `x ∈ {0,1}^{ℓ(k)}` from `B` send `committed` to `A`; on `open` from `B` send `(open, x)` to `A`.
  One message per activation, so the printed behaviour is a machine of the model.
* `ipsWrap P self core` — the interface of **footnote 12**: "Whenever the functionality gets an
  input, the adversary is informed about the length of that input. Whenever the functionality makes
  an output, the adversary is informed about the length of that output and may decide when this
  output is to be scheduled." The `core` is a reactive randomized function (state, sender, input) ↦
  (state, list of outputs `(recipient, message)`); the wrapper feeds it the inputs of the parties `P`
  and of the adversary, queues its outputs, sends the adversary one notification `(input, sender,
  |m|, [(j, recipient, |output_j|)])` per input, and delivers the `j`-th queued output when the
  adversary sends `(deliver, j)`. Messages from any other sender are ignored.
* `F_OT`, `F_ROT`, `F_AND` (Definitions 8, 9, 30) are the cores of the printed definitions inside
  this interface. **Correction** (declared in the theorem items): as printed, `F_ROT` ("send `(s₀,
  s₁)` to `A` and `s := s_c` to `B`") and `F_AND` ("sends `a·b` to Alice and Bob") send two messages
  in one activation, which no machine of the model can do (p. 11: one outgoing message per
  activation), and the printed `F_OT` gives the simulator no notice of the receiver's input, so that
  for corrupted Alice no simulator can reproduce the moment at which the honest Bob, having his
  input, answers the adversary. The paper's own convention for functionalities in Section 6
  (footnote 12, the interface of [IPS08]/[Can01]) repairs both.
* `ipsFunc P self core` — **non-trivial protocols** (correction, moderation): with the bare
  footnote-12 interface the adversary may withhold every output, so the protocol whose parties never
  do anything emulates every such functionality. Outputs are therefore guaranteed when no party is
  corrupted: for the corruption set `∅` a party obtains its queued output by sending `fetch`
  (`ipsWrapFetch`); for every other corruption set the adversary schedules the outputs (`ipsWrap`).
  `F_OT`, `F_ROT`, `F_AND` and the functionality of Theorem 28 are `ipsFunc` functionalities.
* `F_ROT` depends on whether `A` is corrupted (Definition 9), so it is a `Functionality` whose machine
  depends on the corruption set.
* `InComHybrid π` — `π` is a protocol in the `F_COM`-hybrid model (p. 15: "`σ^F` is a protocol in
  the `F`-hybrid model"): every machine of `π` that is not a party is an instance of
  `F_COM^{X→Y,ℓ'}` between two parties of `π` (any number of instances, directions and lengths).
-/

namespace QuantumUC

/-! ### Fixed identities -/

/-- The party Alice (`A`). -/
def alice : Str := kw 10
/-- The party Bob (`B`). -/
def bob : Str := kw 11
/-- The identity of `F_OT`. -/
def idFOT : Str := kw 12
/-- The identity of `F_ROT`. -/
def idFROT : Str := kw 13
/-- The identity of `F_AND`. -/
def idFAND : Str := kw 14

/-- The keyword `deliver` of the footnote-12 interface. -/
def kwDeliver : Str := kw 8
/-- The keyword `input` of the footnote-12 notification. -/
def kwInput : Str := kw 9

/-! ### Definition 7: commitment -/

/-- **Definition 7**: `F_COM^{B→A,ℓ}` with identity `self`, recipient `idA`, sender `idB`. State:
`[]` before the commitment, `[x]` after it. -/
def fcomOp (self idA idB : Str) (ℓ : ℕ → ℕ) : MachineOp :=
  progOp self (fun k st snd m _ =>
    if snd = idB then
      match st with
      | [] =>
          match decodeVia (fun x : Str => tup [kwCommit, x]) m with
          | some x => if x.length = ℓ k then ret [x] (some (idA, kwCommitted)) else ret [] none
          | none => ret [] none
      | [x] => if m = kwOpen then ret [x] (some (idA, tup [kwOpen, x])) else ret [x] none
      | _ => ret st none
    else ret st none)

/-! ### The footnote-12 interface -/

/-- A reactive classical functionality core: `(k, state, sender, input) ↦` distribution of
`(new state, outputs (recipient, message))`. -/
abbrev FuncCore := ℕ → List Str → Str → Str → PMF (List Str × List (Str × Str))

/-- The notification of one input of length `len` from `snd`, with the new queued outputs
`outs` numbered from `j₀`. -/
def inputNote (snd : Str) (len j₀ : ℕ) (outs : List (Str × Str)) : Str :=
  tup [kwInput, snd, natStr len,
    tup (outs.mapIdx (fun i o => tup [natStr (j₀ + i), o.1, natStr o.2.length]))]

/-- One activation of the **footnote 12 interface** around `core`, for the parties `P`. State:
`[tup coreState, tup queue]`; a queued output is `tup [recipient, message]`, a delivered one `ε`. -/
def ipsStep (P : Set Str) (core : FuncCore) : ℕ → List Str → Str → Str → Str → PMF ProgOut :=
  fun k st snd m _ =>
    let cs := (untup (st.getD 0 [])).getD []
    let queue := (untup (st.getD 1 [])).getD []
    match (if snd = adversary then decodeVia (fun j : ℕ => tup [kwDeliver, natStr j]) m else none) with
    | some j =>
        match untup (queue.getD j []) with
        | some [r, o] => ret [tup cs, tup (queue.set j [])] (some (r, o))
        | _ => ret st none
    | none =>
        if snd ∈ P ∨ snd = adversary then
          (core k cs snd m).map (fun res =>
            ⟨[tup res.1, tup (queue ++ res.2.map (fun o => tup [o.1, o.2]))],
             some (adversary, inputNote snd m.length queue.length res.2), []⟩)
        else ret st none

/-- **Footnote 12 interface** around `core`, for the parties `P`, with identity `self`: every input
is announced to the adversary with its length (and the lengths and recipients of the outputs it
causes), and the `j`-th queued output is sent when the adversary sends `(deliver, j)`. -/
def ipsWrap (P : Set Str) (self : Str) (core : FuncCore) : MachineOp :=
  progOp self (ipsStep P core)

/-- The keyword `fetch` (delivery on request of the recipient, `ipsWrapFetch`). -/
def kwFetch : Str := kw 7

/-- The position of the first queued, undelivered output for the recipient `r`. -/
def pendingFor (r : Str) (queue : List Str) : Option ℕ :=
  queue.findIdx? (fun e => decide (∃ o : Str, untup e = some [r, o]))

/-- The footnote-12 interface in which, in addition, a party `p ∈ P` obtains its first queued,
undelivered output by sending `fetch` (the output is then sent to `p`). -/
def ipsWrapFetch (P : Set Str) (self : Str) (core : FuncCore) : MachineOp :=
  progOp self (fun k st snd m q =>
    if snd ∈ P ∧ m = kwFetch then
      let cs := (untup (st.getD 0 [])).getD []
      let queue := (untup (st.getD 1 [])).getD []
      match pendingFor snd queue with
      | some j =>
          match untup (queue.getD j []) with
          | some [r, o] => ret [tup cs, tup (queue.set j [])] (some (r, o))
          | _ => ret st none
      | none => ret st none
    else ipsStep P core k st snd m q)

/-- **A functionality with the footnote-12 interface, for non-trivial protocols** (correction,
declared in the theorem items). With the bare footnote-12 interface the adversary may withhold every
output forever, so the protocol in which no party ever does anything emulates every such
functionality (the simulator never delivers); Theorem 28 would be satisfied by that protocol and
Theorem 31 would be false. As in the UC literature (non-trivial protocols, [CLOS02]), outputs are
guaranteed when no party is corrupted: for the corruption set `∅` every party can fetch its queued
outputs (`ipsWrapFetch`); for every other corruption set the adversary schedules the outputs
(`ipsWrap`). The core may depend on the corruption set (Definition 9). -/
def ipsFunc (P : Set Str) (self : Str) (core : Set Str → FuncCore) : Functionality :=
  ⟨self, fun C => if C = ∅ then ipsWrapFetch P self (core C) else ipsWrap P self (core C)⟩

/-! ### Cores of Definitions 8, 9, 30 -/

/-- `m` encodes a pair `(s₀, s₁)` of `ℓ`-bit strings. -/
def IsPairInput (ℓ : ℕ) (m : Str) : Prop :=
  ∃ s₀ s₁ : Str, m = tup [s₀, s₁] ∧ s₀.length = ℓ ∧ s₁.length = ℓ

/-- `m` encodes a bit. -/
def IsBitInput (m : Str) : Prop := m = [false] ∨ m = [true]

/-- `s_c` from the pair input `pr = tup [s₀, s₁]` and the bit input `c = [b]`. -/
def choose2 (pr c : Str) : Str :=
  match untup pr with
  | some [s₀, s₁] => if c = [true] then s₁ else s₀
  | _ => []

/-- **Definition 8 core** (`F_OT^{A→B,ℓ}`): on the first `(s₀, s₁)` from `A` (`s_i ∈ {0,1}^{ℓ(k)}`)
and the first bit `c` from `B`, output `s_c` to `B` (once, when both are present). State
`[input of A or ε, input of B or ε]`. -/
def otCore (idA idB : Str) (ℓ : ℕ → ℕ) : FuncCore := fun k st snd m =>
  let a := st.getD 0 []
  let b := st.getD 1 []
  let a' := if snd = idA ∧ a = [] ∧ IsPairInput (ℓ k) m then m else a
  let b' := if snd = idB ∧ b = [] ∧ IsBitInput m then m else b
  if (a = [] ∨ b = []) ∧ a' ≠ [] ∧ b' ≠ [] then PMF.pure ([a', b'], [(idB, choose2 a' b')])
  else PMF.pure ([a', b'], [])

/-- **Definition 9 core** (`F_ROT^{A→B,ℓ}`). If `A` is uncorrupted: on the first bit `c` from `B`,
choose `s₀, s₁ ∈ {0,1}^{ℓ(k)}` uniformly and output `(s₀, s₁)` to `A` and `s_c` to `B`. If `A` is
corrupted: the core of `F_OT`. -/
def rotCore (idA idB : Str) (ℓ : ℕ → ℕ) (aCorrupt : Bool) : FuncCore :=
  if aCorrupt then otCore idA idB ℓ else fun k st snd m =>
    if snd = idB ∧ st = [] ∧ IsBitInput m then
      (uniformStr (ℓ k)).bind (fun s₀ => (uniformStr (ℓ k)).map (fun s₁ =>
        ([m], [(idA, tup [s₀, s₁]), (idB, choose2 (tup [s₀, s₁]) m)])))
    else PMF.pure (st, [])

/-- **Definition 30 core** (`F_AND`): on the first bit `a` from Alice and the first bit `b` from Bob,
output `a·b` to Alice and to Bob. -/
def andCore (idA idB : Str) : FuncCore := fun _ st snd m =>
  let a := st.getD 0 []
  let b := st.getD 1 []
  let a' := if snd = idA ∧ a = [] ∧ IsBitInput m then m else a
  let b' := if snd = idB ∧ b = [] ∧ IsBitInput m then m else b
  if (a = [] ∨ b = []) ∧ a' ≠ [] ∧ b' ≠ [] then
    PMF.pure ([a', b'], [(idA, [a' = [true] ∧ b' = [true]]), (idB, [a' = [true] ∧ b' = [true]])])
  else PMF.pure ([a', b'], [])

/-! ### The functionalities -/

/-- **Definition 8**: `F_OT^{A→B,ℓ}` (sender Alice, recipient Bob), footnote-12 interface,
outputs guaranteed without corruption (`ipsFunc`). -/
def FOT (ℓ : ℕ → ℕ) : Functionality :=
  ipsFunc {alice, bob} idFOT (fun _ => otCore alice bob ℓ)

/-- **Definition 9**: `F_ROT^{A→B,ℓ}`, behaviour depending on whether Alice is corrupted,
footnote-12 interface, outputs guaranteed without corruption (`ipsFunc`). -/
def FROT (ℓ : ℕ → ℕ) : Functionality :=
  ipsFunc {alice, bob} idFROT (fun C => rotCore alice bob ℓ (decide (alice ∈ C)))

/-- **Definition 30**: `F_AND`, footnote-12 interface, outputs guaranteed without corruption
(`ipsFunc`). -/
def FAND : Functionality :=
  ipsFunc {alice, bob} idFAND (fun _ => andCore alice bob)

/-! ### The `F_COM`-hybrid model -/

/-- `π` is a protocol in the `F_COM`-hybrid model: every machine of `π` that is not a party is an
instance `F_COM^{X→Y,ℓ'}` (sender `X`, recipient `Y`, both parties of `π`, any length `ℓ'`). -/
def InComHybrid (π : Protocol) : Prop :=
  ∀ (id : Str) (M : MachineOp), π.mach id = some M → id ∉ π.parties →
    ∃ (X Y : Str) (ℓ' : ℕ → ℕ), X ∈ π.parties ∧ Y ∈ π.parties ∧ M = fcomOp id Y X ℓ'

end QuantumUC


