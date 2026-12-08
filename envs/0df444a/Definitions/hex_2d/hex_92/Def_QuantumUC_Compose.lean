-- Prove2me | Definitions.hex_2d.hex_92.Def_QuantumUC_Compose
-- name    : QuantumUC_Compose
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:22.9029+00:00
-- url     : https://prove2.me/theorems/2d92e0f9-f820-554e-974e-de4d577419ca
-- title:
--   The composed protocol $\sigma^\pi$ (Section 2.3)
-- statement:
--   $\sigma^\pi$: "$\sigma$ invokes (up to polynomially many) instances of $\pi$ … $\sigma$ plays the role of the environment from the point of view of $\pi$ … $Z$ then talks only to $\sigma$" (p. 15). `compose σ π p caller`: for a polynomial $p$ and a caller map, the machines of $\sigma$ together with instances $j<p(k)$ of the machines of $\pi$, instance $j$ of machine $a$ having identity `inst j a`. The machine `caller j a` of $\sigma$ (if any) plays the environment for the machine $a$ of instance $j$ (it gives its inputs and receives its outputs); messages inside an instance and with the adversary are delivered with tagged identities; a message to an instance machine from any other sender (in particular from $Z$) is ignored. Instances $j\ge p(k)$ send nothing. $parties_{\sigma^\pi}=parties_\sigma\cup\{$`inst j a` $: a\in parties_\pi\}$.
--
--   **Formalization Note** The paper defines $\sigma^\pi$ in prose; this is a reading. The caller map is a parameter, so any machine of $\sigma$ can take any role of any instance; the role matching `caller j a = some a` of the $F$-hybrid model with dummy parties is one choice.
-- source:
--   arXiv:0910.2912v1, Section 2.3, p. 15

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security
import Definitions.hex_4f.hex_48.Def_QuantumUC_Program

set_option autoImplicit false

noncomputable section
open Classical

/-!
# The composed protocol `σ^π` (Section 2.3, p. 15)

Unruh, arXiv:0910.2912v1, Section 2.3: "by `σ^π` we denote the protocol where `σ` invokes (up to
polynomially many) instances of `π`. That is, in `σ^π` the machines from `σ` and from `π` run
together in one network, and the machines from `σ` access the inputs and outputs of `π`. (That is,
`σ` plays the role of the environment from the point of view of `π`. In particular, `Z` then talks
only to `σ` and not to the subprotocol `π` directly.)"

Reading (the paper gives no formal definition):
* `σ` may invoke the instances `j < p(k)` of `π` for a polynomial `p` (the bound of `σ`); instance
  `j` of the machine `a` of `π` has identity `inst j a`. Instances `j ≥ p(k)` send nothing.
* Routing: a caller map `caller j a` names the machine of `σ` that plays the environment for the
  machine `a` of instance `j` (gives its inputs and receives its outputs); `none` = no caller. The
  map is arbitrary (Theorem 13 quantifies over it), e.g. the role matching `caller j a = a` of the
  `F`-hybrid model with dummy parties, or the assignment of the two roles of an OT instance to any
  pair of parties of a multi-party `σ` (as in the proof of Theorem 28). Messages between machines of one instance and with the
  adversary are delivered with tagged identities. A message to an instance machine from any other
  sender (in particular from `Z`) is ignored: the instance machine sends nothing.
* `parties_{σ^π} = parties_σ ∪ {inst j a : a ∈ parties_π}`.
Identities of `σ` take precedence over the tagged ones in case of a clash.
-/

namespace QuantumUC

/-- The identity of instance `j` of the machine `a` of the subprotocol. -/
def inst (j : ℕ) (a : Str) : Str := tup [kw 17, natStr j, a]

/-- Parse a tagged identity. -/
def parseInst (s : Str) : Option (ℕ × Str) := decodeVia (fun p : ℕ × Str => inst p.1 p.2) s

/-- Admissible incoming messages for instance `j` of `a`: from its caller `cl` (a machine of `σ`),
from the adversary, or from a machine of instance `j`. -/
def InstAdmissible (cl : Option Str) (j : ℕ) (a : Str) (x : Str) : Prop :=
  ∃ s m : Str, parseMsg x = some (s, inst j a, m) ∧
    (cl = some s ∨ s = adversary ∨ ∃ b : Str, s = inst j b)

/-- Translation of an incoming message into the instance's own identities: the caller `cl` becomes
`environment`, `inst j b` becomes `b`. -/
def instIn (cl : Option Str) (j : ℕ) (a : Str) (x : Str) : Str :=
  match parseMsg x with
  | some (s, _, m) =>
      if cl = some s then msg environment a m
      else if s = adversary then msg adversary a m
      else match parseInst s with
        | some (_, b) => msg b a m
        | none => []
  | none => []

/-- Translation of an outgoing message of the inner machine `a`: to `environment` goes to the
caller `cl` (nothing is sent if there is no caller), to `adversary` stays, to `b` goes to
`inst j b`; the sender becomes `inst j a`. -/
def instOut (cl : Option Str) (j : ℕ) (a : Str) (y : Str) : Str :=
  match parseMsg y with
  | some (s, r, m) =>
      if s = a then
        (if r = environment then (match cl with | some c => msg (inst j a) c m | none => [])
         else if r = adversary then msg (inst j a) adversary m
         else msg (inst j a) (inst j r) m)
      else []
  | none => []

/-- Instance `j < p(k)` of the machine `M` with identity `a` inside `σ^π`, with caller `cl`. -/
def instOp (p : Polynomial ℕ) (cl : Option Str) (j : ℕ) (a : Str) (M : MachineOp) : MachineOp :=
  fun k ρ =>
  if j < p.eval k then
    classRewrite (instOut cl j a)
        (M k (classRewrite (instIn cl j a) (keepClass {x | InstAdmissible cl j a x} ρ)))
      + classRewrite (fun _ => []) (keepClass {x | ¬ InstAdmissible cl j a x} ρ)
  else silentOp k ρ

/-- **`σ^π`** (Section 2.3, reading above), `σ` invoking at most `p(k)` instances of `π`, the machine
`a` of instance `j` having the caller `caller j a`. -/
def compose (σ π : Protocol) (p : Polynomial ℕ) (caller : ℕ → Str → Option Str) : Protocol where
  mach := fun id =>
    match σ.mach id with
    | some M => some M
    | none =>
        match parseInst id with
        | some (j, a) => (π.mach a).map (instOp p (caller j a) j a)
        | none => none
  parties := σ.parties ∪ {id | ∃ (j : ℕ) (a : Str), a ∈ π.parties ∧ id = inst j a}

end QuantumUC


