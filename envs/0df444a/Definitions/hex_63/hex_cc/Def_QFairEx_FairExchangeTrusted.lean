-- Prove2me | Definitions.hex_63.hex_cc.Def_QFairEx_FairExchangeTrusted
-- name    : QFairEx_FairExchangeTrusted
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T19:13:50.932168+00:00
-- url     : https://prove2.me/theorems/63cc91a7-eb01-575a-b413-721ffe18bfca
-- title:
--   The fair-exchange protocol: storage wires, schedule, and the trusted party's classical program (Protocols 6.6–6.10)
-- statement:
--   The classical side of the construction of Section 6, for security parameter $\kappa$, a code, input widths $\ell_0,\ell_1$ and compiled verification circuits $\mathsf{Ver}_0,\mathsf{Ver}_1$. Parties are indexed by a Boolean ($P_0$, $P_1$).
--
--   **Storage wires** (`SWire`): for each party $p$ and input qubit $i$ the block $\tilde L_i$ of the encoded EPR pair that is sent to the sender; for each $p$ and logical wire $a$ of $\mathsf{Ver}_p$ the block of the ciphertext $\tilde\rho_p$ (for an input wire, the retained half $\tilde R_{i,*}$; for an auxiliary wire, a block of the encoding of $\omega_p$); for each unitary instruction, each of its two calls of $\Pi_{gate}$, each physical coordinate and each logical wire, four trap qubits (the qubits of $T_0$ and $T_+$, and a $|0\rangle$ and a $|+\rangle$ supply qubit from which $S_0$, $S_+$ are assembled); for each measurement instruction and coordinate, one $|0\rangle$ trap. Every wire has an independent uniform Pauli pad whose key the trusted party holds.
--
--   **Classical state** (`TState`): the key of every wire; the identified party, if any (Definition 6.1); the suspicion counters, per verification and party, capped at $\kappa$; the recorded measurement outcomes; the corrected physical outcomes of the current measurement; the reported teleportation labels; and the permutations and re-encryption pad of the current iteration of Protocol 6.7.
--
--   **Schedule** (`plan`): input encoding by $P_0$, then by $P_1$; $\Pi_{OneSide}$ for $\mathsf{Ver}_0$ and then for $\mathsf{Ver}_1$, where each unitary instruction is two calls of $\Pi_{gate}$ (call i: verifier evaluates $G'$, sender checks; call ii: sender evaluates the identity, verifier checks), each over all physical coordinates with one round for the evaluator and one for the checker, and each measurement instruction is one round per coordinate with the verifier as evaluator; finally the release. After an identification every active role goes to the other party.
--
--   **Requests** (`send`), with fresh uniform $\pi_E$, $R$, $\pi_0$, $\pi_+$:
--   - encoding: lend the blocks $\tilde L_i$ with their pads $F_i$;
--   - $\Pi_{gate}$, steps 1(a): lend $\pi_E(D,T_0,T_+)$ with $R$ and the physical gate $U$ (and the broadcast control bit); step 1(d): lend $\pi_0(T_0',S_0)$, $\pi_+(T_+',S_+)$, where $S_0$, $S_+$ exchange their basis choices on wire $j$ when $U=H_j$;
--   - $\Pi_{meas}$, step 1(a): lend $\pi_E(D,T_0)$;
--   - release (Protocol 6.10, step 5): swap the ciphertexts with their keys if nobody is identified and $f_0=f_1=\mathrm{acc}$; return each ciphertext to its owner if nobody is identified and some $f_p=\mathrm{rej}$; otherwise only the party that is not identified receives its own ciphertext with `rej`.
--
--   **Processing of replies** (`recv`):
--   - encoding: $Q^{(0)}_{i,*}:=Q^{(init)}_{i,*}\overline{P_i}$, a missing label being $I$;
--   - $\Pi_{gate}$: $Q_i^{new}:=R_D\,UQ_iU^\dagger$; then $(e_{0,E},e_{0,C}):=\pi_0^{-1}(m_0)\oplus\big(x(U^\dagger R_0UK_0),x(L_0)\big)$ and $(e_{+,E},e_{+,C}):=\pi_+^{-1}(m_+)\oplus\big(z(U^\dagger R_+UK_+),z(L_+)\big)$ with $L_b=U^\dagger F_b$ for a Pauli $U$ and $L_b=U^\dagger F_bU$ otherwise; "If either $e_{0,C}$ or $e_{+,C}$ is nonzero, CTQS identifies the checker. Otherwise, if either $e_{0,E}$ or $e_{+,E}$ is nonzero, it increments ctr and identifies the evaluator when $\mathrm{ctr}\ge\kappa$"; the first identification is final;
--   - $\Pi_{meas}$: $(y_i,e_0):=\pi_E^{-1}(m)\oplus\big(x(Q_{i,j}),x(K_0)\big)$, identification of the evaluator if $e_0\ne0$, and after the last coordinate the outcome $y:=\mathsf{QECC.Dec}_Z((y_i)_i)$;
--   - malformed outcome strings are replaced by all-zero strings.
--
--   **Simulator mode.** The same program is run by the simulator of Protocol 7.2 for a corrupted $P_c$ (`mode = some c`) with the changes of its steps 1–2: the honest party's encoding invocation sends nothing; the reported labels are kept and the ciphertext keys stay $I$; in $\Pi_{meas}$ the data reports are neither corrected nor decoded, and the logical outcome of an added measurement is a fresh uniform bit while no outcome is recorded for the other measurements; nothing is released in the last round.
--
--   **Reading notes.** The party that is not active in a round of a unitary instruction also hears the broadcast control bit; an identified party receives nothing further. Replacement qubits of the missing-register rule are not needed, since lent wires always return and an omission is an arbitrary corruption of them.
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), Protocol 6.6 (pp.36–37), Protocol 6.7 (pp.37–39), Protocol 6.8 (p.40), "Missing responses" (pp.40–41), Protocol 6.9 (pp.41–42), Protocol 6.10 (pp.42–43), Definition 6.1 (p.34); Protocol 7.2 steps 1–2 (pp.44–45)

import Mathlib
import Definitions.hex_81.hex_87.Def_QFairEx_CompiledCircuit
import Definitions.hex_51.hex_47.Def_QFairEx_StorageModel

set_option autoImplicit false

noncomputable section

namespace QFairEx

open InvariantMoneySecurity.Decomposition (Bits)

/-!
# The fair-exchange protocol `Π_FE`: schedule and the trusted party's classical program

Chung, Lee, Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of
2026-11-02, sha256 0099b883…), §6.3–§6.6: Protocol 6.6 (input encoding, pp.36–37), Protocol 6.7
(`Π_gate`, pp.37–39), Protocol 6.8 (`Π_meas`, p.40), "Missing responses" (pp.40–41),
Protocol 6.9 (`Π_OneSide`, pp.41–42), Protocol 6.10 (fair exchange, pp.42–43), and the changes
made by the simulator of Protocol 7.2 (pp.44–45).

Parties are indexed by `Bool`: `false` is `P₀` and `true` is `P₁`. The public parameters are the
security parameter `κ`, the code `Q`, the input widths `n false = ℓ₀`, `n true = ℓ₁`, and the
compiled verification circuits `V false = Ver₀`, `V true = Ver₁`.

The same classical program is run by the trusted party of `Π_FE` (`mode = none`) and by the
simulator of Protocol 7.2 for a corrupted `P_c` (`mode = some c`), with the changes that
Protocol 7.2 prescribes.
-/

namespace FE

variable (κ : ℕ) (Q : Code) {n : Bool → ℕ} (V : (p : Bool) → CompiledCircuit (n p))

/-- **The storage wires of the trusted party** (the trusted inventory of §6.1, p.33).

* `epr p i c`: physical qubit `c` of the block `L̃_i` of the `i`-th encoded EPR pair for the
  input of `P_p` (the half that is sent to the sender in Protocol 6.6).
* `data p a c`: physical qubit `c` of the block of logical wire `a` of the ciphertext of the
  `p`-verification. For an input wire `a = i` this is the retained half `R̃_{i,*}` of the encoded
  EPR pair; for an auxiliary wire it is a block of the encoding of `ω_p`.
* `gtrap p t pass c a kind`: the trap qubits for instruction `t` of the `p`-verification, call
  `pass` (`false` is call i of Protocol 6.9, step 2(a); `true` is call ii), physical coordinate
  `c`, logical wire `a`: `kind = 0` is the qubit of `T₀` (`|0⟩`), `1` of `T₊` (`|+⟩`), `2` a
  `|0⟩` qubit and `3` a `|+⟩` qubit of the supply from which `S₀`, `S₊` are assembled.
* `mtrap p t c`: the `|0⟩` trap of Protocol 6.8 for instruction `t`, physical coordinate `c`.

Every wire carries an independent uniform Pauli pad whose key the trusted party holds. (The
replacement qubits of the missing-register rule are not needed: in this model lent wires always
return, and an omission is an arbitrary corruption of them.) -/
inductive SWire : Type
  | epr (p : Bool) (i : Fin (n p)) (c : Fin Q.len)
  | data (p : Bool) (a : Fin (V p).width) (c : Fin Q.len)
  | gtrap (p : Bool) (t : Fin (V p).T) (pass : Bool) (c : Fin Q.len) (a : Fin (V p).width)
      (kind : Fin 4)
  | mtrap (p : Bool) (t : Fin (V p).T) (c : Fin Q.len)
  deriving DecidableEq, Fintype

/-- **The classical state of the trusted party.**

* `key`: the Pauli key of every storage wire.
* `ident`: the party identified as cheating, if any (Definition 6.1).
* `ctr p b`: the suspicion counter of `P_b` in the `p`-verification, capped at `κ`.
* `outc p t`: the recorded outcome of measurement instruction `t` of the `p`-verification.
* `ys`: the corrected physical outcomes `y_i` of the current invocation of `Π_meas`.
* `lab p i`: the teleportation label `P_i` reported by `P_p` in Protocol 6.6.
* `piE`, `R`, `pi0`, `piP`: the permutations and re-encryption pad of the current iteration of
  Protocol 6.7 (`π_E`, `R`, `π₀`, `π₊`); `pi0` also holds `π_E ∈ Sym₂` of Protocol 6.8. -/
structure TState where
  key : Pad (SWire Q V)
  ident : Option Bool
  ctr : Bool → Bool → Fin (κ + 1)
  outc : (p : Bool) → Fin (V p).T → Bool
  ys : Fin Q.len → Bool
  lab : (p : Bool) → Fin (n p) → Bool × Bool
  piE : Equiv.Perm (Fin 3)
  R : (p : Bool) → Fin 3 × Fin (V p).width → Bool × Bool
  pi0 : Equiv.Perm (Fin 2)
  piP : Equiv.Perm (Fin 2)
  deriving DecidableEq

instance : Fintype (TState κ Q V) :=
  Fintype.ofInjective
    (fun s => (((s.key, s.ident), (s.ctr, s.outc)), ((s.ys, s.lab), (s.piE, s.R)), (s.pi0, s.piP)))
    (by
      intro a b h
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨⟨h5, h6⟩, h7, h8⟩, h9, h10⟩ := h
      subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      rfl)

/-- The initial classical state for the pad key `k`. -/
def initState (k : Pad (SWire Q V)) : TState κ Q V where
  key := k
  ident := none
  ctr := fun _ _ => 0
  outc := fun _ _ => false
  ys := fun _ => false
  lab := fun _ _ => (false, false)
  piE := 1
  R := fun _ _ => (false, false)
  pi0 := 1
  piP := 1

/-- The fresh randomness of the trusted party in one round: `π_E ∈ Sym₃`, the pad
`R ∈ P^{⊗3w}`, and two permutations in `Sym₂`, all uniform and independent. -/
abbrev Coin : Type :=
  Equiv.Perm (Fin 3) × ((p : Bool) → Fin 3 × Fin (V p).width → Bool × Bool) ×
    Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)

/-- **A classical message of the trusted party to an exchange party.**

* `idle`: nothing is asked of the party in this round.
* `bcast b`: the party is not active in this round of a unitary instruction; it hears the
  broadcast control bit `b` (Protocol 6.9, step 2(a): "CTQS reads and broadcasts `b`").
* `encode F`: Protocol 6.6, step 1: the pads `F_i` of the lent halves, in slot order.
* `eval b U R`: Protocol 6.7, step 1(a): the physical gate `U` (on wire positions) and the pad
  `R` in transmitted order.
* `check b U`: Protocol 6.7, step 1(d).
* `measure`: Protocol 6.8, step 1(a).
* `deliver d K`: Protocol 6.10, step 5: the decision and the key of the released ciphertext. -/
inductive Msg : Type
  | idle
  | bcast (b : Bool)
  | encode (F : List (Bool × Bool))
  | eval (b : Bool) (U : PGate ℕ) (R : List (Bool × Bool))
  | check (b : Bool) (U : PGate ℕ)
  | measure
  | deliver (d : Bool) (K : List (Bool × Bool))

/-- **The rounds of the protocol.** One round is a request of the trusted party together with
the response of the party addressed.

* `encode p`: Protocol 6.6 with `P_p` as the sender.
* `gateA p t pass c`: steps 1(a)–(b) of Protocol 6.7 (the evaluator) for instruction `t` of the
  `p`-verification, call `pass`, physical coordinate `c`.
* `gateB p t pass c`: steps 1(c)–(f) (the checker).
* `meas p t c`: one physical coordinate of Protocol 6.8.
* `deliver`: step 5 of Protocol 6.10. -/
inductive Step : Type
  | encode (p : Bool)
  | gateA (p : Bool) (t : Fin (V p).T) (pass : Bool) (c : Fin Q.len)
  | gateB (p : Bool) (t : Fin (V p).T) (pass : Bool) (c : Fin Q.len)
  | meas (p : Bool) (t : Fin (V p).T) (c : Fin Q.len)
  | deliver

/-- The rounds of `Π_OneSide` for the `p`-verification (Protocol 6.9, step 2): each unitary
instruction is two calls of `Π_gate` (call i, then call ii with the identity gate), each over all
physical coordinates; each measurement instruction is one call of `Π_meas`. -/
def verifPlan (p : Bool) : List (Step Q V) :=
  (List.finRange (V p).T).flatMap fun t =>
    match (V p).instr t with
    | Instr.gate _ _ =>
        [false, true].flatMap fun pass =>
          (List.finRange Q.len).flatMap fun c => [Step.gateA p t pass c, Step.gateB p t pass c]
    | Instr.meas _ _ => (List.finRange Q.len).map fun c => Step.meas p t c

/-- The rounds of Protocol 6.10, in order: the two input encodings, the two verifications, the
release. -/
def plan : List (Step Q V) :=
  [Step.encode false, Step.encode true] ++ verifPlan Q V false ++ verifPlan Q V true ++
    [Step.deliver]

/-- The step of round `r` (rounds are numbered from `1`). -/
def stepAt (r : ℕ) : Option (Step Q V) := if r = 0 then none else (plan Q V)[r - 1]?

variable {κ Q V}

/-- The party that plays a role assigned to `P_b` by the schedule: `P_b` itself, or the other
party once a party has been identified (Definition 6.1: "assigns all active roles for the
remainder of the construction to the other party"). -/
def actual (ident : Option Bool) (b : Bool) : Bool :=
  match ident with
  | none => b
  | some x => !x

/-- Give the message `m` and the slots `sl` to the party `who`; the other party receives `other`,
or `idle` if it has been identified. -/
def route (ident : Option Bool) (who : Bool) (m : Msg) (sl : List (SWire Q V)) (other : Msg) :
    (Msg × Msg) × (List (SWire Q V) × List (SWire Q V)) :=
  let o : Msg := if ident = some (!who) then Msg.idle else other
  if who = false then ((m, o), (sl, [])) else ((o, m), ([], sl))

/-- The physical gate `U = G'_c` of instruction `t`, call `pass`, physical coordinate `c`: the
`c`-th coordinate of the transversal form of the resolved gate `G'` in call i, and the identity
in call ii. -/
def physGate (s : TState κ Q V) (p : Bool) (t : Fin (V p).T) (pass : Bool) (c : Fin Q.len) :
    PGate (Fin (V p).width) :=
  if pass then PGate.id else Q.trans ((V p).resolved (s.outc p) t) c

/-- The supply wire used for `S₀` (`plus = false`) or `S₊` (`plus = true`) on logical wire `a`:
the `|0⟩` supply for `S₀` and the `|+⟩` supply for `S₊`, exchanged on wire `j` when `U = H_j`
(Protocol 6.7, step 1(c)). -/
def checkerWire (p : Bool) (t : Fin (V p).T) (pass : Bool) (c : Fin Q.len)
    (U : PGate (Fin (V p).width)) (plus : Bool) (a : Fin (V p).width) : SWire Q V :=
  let swapped : Bool := match U with
    | PGate.had j => decide (j = a)
    | _ => false
  SWire.gtrap p t pass c a (if xor plus swapped then 3 else 2)

/-- The wires of the released ciphertext `ρ̃_{p,out}`: the blocks of the output wires in output
order, each block in coordinate order. -/
def outSlots (p : Bool) : List (SWire Q V) :=
  (List.finRange (n p)).flatMap fun k =>
    (List.finRange Q.len).map fun c => SWire.data p ((V p).out k) c

/-- The label of the `i`-th input wire of the `p`-verification. -/
def inLabel (p : Bool) (i : Fin (n p)) : Fin (V p).width := Fin.castAdd (V p).aux i

/-- **The trusted party's request in round `r`** from state `s` with fresh randomness `ω`: its
new state, the two messages and the two lists of lent wires.

In the mode `some c` (the simulator for a corrupted `P_c`) the input-encoding invocation of the
honest party sends nothing, and nothing is released in the last round (the simulator's delivery
follows its interaction with the functionality). -/
def send (mode : Option Bool) (r : ℕ) (s : TState κ Q V) (ω : Coin V) :
    TState κ Q V × (Msg × Msg) × (List (SWire Q V) × List (SWire Q V)) :=
  match stepAt Q V r with
  | none => (s, (Msg.idle, Msg.idle), ([], []))
  | some (Step.encode p) =>
      if mode = none ∨ mode = some p then
        let sl : List (SWire Q V) :=
          (List.finRange (n p)).flatMap fun i => (List.finRange Q.len).map fun c => SWire.epr p i c
        (s, route none p (Msg.encode (sl.map s.key)) sl Msg.idle)
      else (s, (Msg.idle, Msg.idle), ([], []))
  | some (Step.gateA p t pass c) =>
      let U := physGate s p t pass c
      let W := (V p).wires t.val
      let E := actual s.ident (if pass then p else !p)
      let reg : Fin 3 → List (SWire Q V) := fun q =>
        if q = 0 then W.map (fun a => SWire.data p a c)
        else if q = 1 then W.map (fun a => SWire.gtrap p t pass c a 0)
        else W.map (fun a => SWire.gtrap p t pass c a 1)
      let sl := (List.finRange 3).flatMap fun q => reg (ω.1.symm q)
      let Rm := (List.finRange 3).flatMap fun q => W.map fun a => ω.2.1 p (q, a)
      let b := (V p).control (s.outc p) t
      ({ s with piE := ω.1, R := Function.update s.R p (ω.2.1 p) },
        route s.ident E (Msg.eval b (U.map (fun a => W.idxOf a)) Rm) sl (Msg.bcast b))
  | some (Step.gateB p t pass c) =>
      let U := physGate s p t pass c
      let W := (V p).wires t.val
      let K := actual s.ident (if pass then !p else p)
      let pair0 : Fin 2 → List (SWire Q V) := fun q =>
        if q = 0 then W.map (fun a => SWire.gtrap p t pass c a 0)
        else W.map (checkerWire p t pass c U false)
      let pairP : Fin 2 → List (SWire Q V) := fun q =>
        if q = 0 then W.map (fun a => SWire.gtrap p t pass c a 1)
        else W.map (checkerWire p t pass c U true)
      let sl := ((List.finRange 2).flatMap fun q => pair0 (ω.2.2.1.symm q)) ++
        ((List.finRange 2).flatMap fun q => pairP (ω.2.2.2.symm q))
      let b := (V p).control (s.outc p) t
      ({ s with pi0 := ω.2.2.1, piP := ω.2.2.2 },
        route s.ident K (Msg.check b (U.map (fun a => W.idxOf a))) sl (Msg.bcast b))
  | some (Step.meas p t c) =>
      match (V p).measured t with
      | none => (s, (Msg.idle, Msg.idle), ([], []))
      | some a =>
          let E := actual s.ident (!p)
          let pair : Fin 2 → List (SWire Q V) := fun q =>
            if q = 0 then [SWire.data p a c] else [SWire.mtrap p t c]
          let sl := (List.finRange 2).flatMap fun q => pair (ω.2.2.1.symm q)
          ({ s with pi0 := ω.2.2.1 }, route s.ident E Msg.measure sl Msg.idle)
  | some Step.deliver =>
      match mode with
      | some _ => (s, (Msg.idle, Msg.idle), ([], []))
      | none =>
          let ct : Bool → Msg × List (SWire Q V) := fun p =>
            (Msg.deliver false ((outSlots p).map s.key), outSlots p)
          match s.ident with
          | none =>
              if (V false).decision (s.outc false) = true ∧ (V true).decision (s.outc true) = true
              then (s, (Msg.deliver true ((outSlots true).map s.key),
                    Msg.deliver true ((outSlots false).map s.key)),
                  (outSlots true, outSlots false))
              else (s, ((ct false).1, (ct true).1), ((ct false).2, (ct true).2))
          | some x => (s, route none (!x) (ct (!x)).1 (ct (!x)).2 Msg.idle)

/-- A reply read as a bit string: positions beyond its length read `false` (the all-zero default
of "Missing responses"). -/
def bitOf (m : List Bool) (k : ℕ) : Bool := m.getD k false

/-- A classical outcome string of prescribed length `len`: "Missing or malformed classical outcome
strings are replaced by all-zero strings of the prescribed length" (p.40). -/
def normalize (len : ℕ) (m : List Bool) : List Bool := if m.length = len then m else []

/-- **The trusted party's processing of the replies of round `r`**; `u` is a fresh uniform bit
(used by the simulator only). -/
def recv (mode : Option Bool) (r : ℕ) (s : TState κ Q V) (rep : List Bool × List Bool)
    (u : Bool) : TState κ Q V :=
  let repOf : Bool → List Bool := fun b => if b = false then rep.1 else rep.2
  match stepAt Q V r with
  | none => s
  | some (Step.encode p) =>
      -- Protocol 6.6, steps 2–3: `Q^{(0)}_{i,*} := Q^{(init)}_{i,*} P̄_i`.
      -- Protocol 7.2, step 1: the simulator sets `Q_{p,0} := I` and keeps the labels.
      if mode = none ∨ mode = some p then
        let lab : Fin (n p) → Bool × Bool := fun i =>
          (bitOf (repOf p) (2 * i.val), bitOf (repOf p) (2 * i.val + 1))
        let s' : TState κ Q V := { s with lab := Function.update s.lab p lab }
        let blocks : List (Fin (n p) × Fin Q.len) :=
          (List.finRange (n p)).flatMap fun i => (List.finRange Q.len).map fun c => (i, c)
        let key' : Pad (SWire Q V) :=
          blocks.foldl
            (fun k ic => Function.update k (SWire.data p (inLabel p ic.1) ic.2)
              ((xor (k (SWire.data p (inLabel p ic.1) ic.2)).1 (Q.rep (lab ic.1) ic.2).1,
                xor (k (SWire.data p (inLabel p ic.1) ic.2)).2 (Q.rep (lab ic.1) ic.2).2)))
            s.key
        if mode = none then { s' with key := key' } else s'
      else s
  | some (Step.gateA p t pass c) =>
      -- Protocol 6.7, step 1(f): `Q_i^{new} := R_D U Q_i U†`.
      let U := physGate s p t pass c
      let W := (V p).wires t.val
      let Qi : Pad (Fin (V p).width) := fun a => s.key (SWire.data p a c)
      let RD : Pad (Fin (V p).width) := fun a => s.R p (s.piE 0, a)
      let N := Pad.mul RD (U.conj Qi)
      { s with key := W.foldl (fun k a => Function.update k (SWire.data p a c) (N a)) s.key }
  | some (Step.gateB p t pass c) =>
      -- Protocol 6.7, step 1(e).
      let U := physGate s p t pass c
      let W := (V p).wires t.val
      let w := W.length
      let E := if pass then p else !p
      let K := actual s.ident (if pass then !p else p)
      let m := normalize (4 * w) (repOf K)
      let bit : ℕ → Fin 2 → Fin (V p).width → Bool := fun pr q a =>
        bitOf m (pr * (2 * w) + q.val * w + W.idxOf a)
      let R0 : Pad (Fin (V p).width) := fun a => s.R p (s.piE 1, a)
      let RP : Pad (Fin (V p).width) := fun a => s.R p (s.piE 2, a)
      let K0 : Pad (Fin (V p).width) := fun a => s.key (SWire.gtrap p t pass c a 0)
      let KP : Pad (Fin (V p).width) := fun a => s.key (SWire.gtrap p t pass c a 1)
      let F0 : Pad (Fin (V p).width) := fun a => s.key (checkerWire p t pass c U false a)
      let FP : Pad (Fin (V p).width) := fun a => s.key (checkerWire p t pass c U true a)
      let L0 := Pad.mul U.pauliPart (U.conj F0)
      let LP := Pad.mul U.pauliPart (U.conj FP)
      let e0E : Fin (V p).width → Bool := fun a =>
        xor (bit 0 (s.pi0 0) a) (Pad.mul (U.conj R0) K0 a).1
      let e0C : Fin (V p).width → Bool := fun a => xor (bit 0 (s.pi0 1) a) (L0 a).1
      let ePE : Fin (V p).width → Bool := fun a =>
        xor (bit 1 (s.piP 0) a) (Pad.mul (U.conj RP) KP a).2
      let ePC : Fin (V p).width → Bool := fun a => xor (bit 1 (s.piP 1) a) (LP a).2
      let failC : Bool := W.any fun a => e0C a || ePC a
      let failE : Bool := W.any fun a => e0E a || ePE a
      match s.ident with
      | some _ => s
      | none =>
          let ctrE : Fin (κ + 1) :=
            ⟨min ((s.ctr p E).val + 1) κ, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
          let ctr' : Bool → Bool → Fin (κ + 1) :=
            Function.update s.ctr p (Function.update (s.ctr p) E ctrE)
          if failC then { s with ident := some K }
          else if failE then
            { s with ctr := ctr', ident := if κ ≤ (s.ctr p E).val + 1 then some E else none }
          else s
  | some (Step.meas p t c) =>
      -- Protocol 6.8, steps 1(c) and 2; Protocol 7.2, step 2(b) for the simulator.
      match (V p).measured t with
      | none => s
      | some a =>
          let E := actual s.ident (!p)
          let m := normalize 2 (repOf E)
          let yi : Bool := xor (bitOf m (s.pi0 0).val) (s.key (SWire.data p a c)).1
          let e0 : Bool := xor (bitOf m (s.pi0 1).val) (s.key (SWire.mtrap p t c)).1
          let ident' : Option Bool :=
            match s.ident with
            | some x => some x
            | none => if e0 then some E else none
          let last : Bool := decide (c.val + 1 = Q.len)
          match mode with
          | none =>
              let ys' := Function.update s.ys c yi
              { s with
                ident := ident',
                ys := ys',
                outc := if last then
                    Function.update s.outc p (Function.update (s.outc p) t (Q.decZ ys'))
                  else s.outc }
          | some _ =>
              { s with
                ident := ident',
                outc := if last && (V p).isMeas true t then
                    Function.update s.outc p (Function.update (s.outc p) t u)
                  else s.outc }
  | some Step.deliver => s

/-- The uniform distribution on a finite sample space pushed forward along `f`. -/
def pushUniform {Ω β : Type} [Fintype Ω] (f : Ω → β) (b : β) : ℝ :=
  open Classical in
  ((Finset.univ.filter (fun ω => f ω = b)).card : ℝ) / (Fintype.card Ω : ℝ)

end FE

end QFairEx


