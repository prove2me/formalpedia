-- Prove2me | Definitions.hex_65.hex_76.Def_QFairEx_Simulator
-- name    : QFairEx_Simulator
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T19:15:12.413146+00:00
-- url     : https://prove2.me/theorems/6576a4f2-1b42-5a63-8ff6-9ba4a04af6f1
-- title:
--   The simulator $\mathsf{Sim}_A$ of Protocol 7.2
-- statement:
--   **Protocol 7.2: the simulator $\mathsf{Sim}_A$ for a corrupted party $A$ playing the role of $P_c$** ($h=1-c$). "The simulator receives the public parameters, the corrupted party's input $I_c$, and its auxiliary register $E$. It runs $A$ on $I_c E$ and interacts with $F_{FE}$ through the corrupted party's interface. It simulates CTQS and $P_h$ in $\Pi_{FE}$ … using the protocol's scheduling and default-message rules throughout."
--
--   **Registers** (`SimW`, `simInventory`). Besides the simulated storage of the trusted party, the simulator holds the register $D_c$ and the registers $M_0,M_1$. Initially: for each $i\in[\ell_c]$ an EPR pair $(L_i,D_i)$ with $\mathsf{QECC.Enc}$ and a uniform pad $F_i$ applied to $L_i$; for each $p$, $w_{p,0}\ell_{code}$ EPR pairs $(M_p,\tilde\rho_{p,0})$ with key $Q_{p,0}:=I$; and the padded traps as in the protocol.
--
--   **Steps 1–2** are the execution, against $A$, of the protocol `simProtocol c`: the trusted party's program in simulator mode, the honest party's steps of $\Pi_{FE}$ on the simulator's registers, and the gates the simulator applies to the registers it keeps (`simOp`):
--   - step 1(b): "Receive the reported teleportation labels $P_i$. Apply $P_i^\dagger$ to each $D_i$";
--   - step 2(a): at each physical coordinate of $\Pi_{gate}$, "Apply $U^*$ to the corresponding qubits of $M_p$, where $U^*$ is the entrywise complex conjugate of $U$", with the key update $Q_i^{new}:=R_DUQ_iU^\dagger$, also in the identity passes;
--   - step 2(b): trap reports are corrected and checked, data reports are not; an added measurement gets an independent uniform bit, from which the public controls are computed;
--   - step 2(c): the verification flags are omitted.
--   This execution runs for all rounds but the release.
--
--   **Step 3.** "If a party was identified, send `abort` to $F_{FE}$ and proceed to Step 5. Otherwise, send $D_c$ to $F_{FE}$ and receive $(d,J)$."
--
--   **Step 4** (`simFinal`). "Set $p:=h$ if $d=\mathrm{acc}$, and $p:=c$ if $d=\mathrm{rej}$. Encode $J$ using $\mathsf{QECC.Enc}^{\otimes w_{p,out}}$ and teleport it by Bell-measuring the encoded register with $M_p$. Let $P$ be the resulting teleportation Pauli. Update … $Q_{p,out}\leftarrow Q_{p,out}P$, and send $(d,\tilde\rho_{p,out},Q_{p,out})$ to $A$."
--
--   **Step 5.** "Run $A$'s final channel and output its register $O_A$. Discard the simulator's remaining registers." After `abort` the adversary receives no final delivery (`simFinalAbort`).
--
--   `simulator1 κ Q V A` is this simulator for an adversary controlling $P_1$ and `simulator0 κ Q V A` for an adversary controlling $P_0$, as simulators of the ideal world of Figure 5.1.
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), §7.1, Protocol 7.2 (pp.44–45)

import Mathlib
import Definitions.hex_83.hex_19.Def_QFairEx_FairExchange
import Definitions.hex_5e.hex_74.Def_QFairEx_IdealWorld

set_option autoImplicit false

noncomputable section

namespace QFairEx

open InvariantMoneySecurity.Decomposition (Bits)

/-!
# The simulator of Protocol 7.2

Chung, Lee, Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of
2026-11-02, sha256 0099b883…), §7.1, Protocol 7.2 (pp.44–45): "The simulator receives the public
parameters, the corrupted party's input `I_c`, and its auxiliary register `E`. It runs `A` on
`I_c E` and interacts with `F_FE` through the corrupted party's interface. It simulates CTQS and
`P_h` in `Π_FE` as follows, using the protocol's scheduling and default-message rules
throughout."

Steps 1 and 2 of Protocol 7.2 are an execution, against the adversary, of the protocol
`simProtocol c` below: the trusted party's program in the mode `some c`, the honest party's steps
of `Π_FE`, the simulator's own registers and its inventory, and the gates that the simulator
applies to the registers it keeps. Steps 3–5 are the interaction with `F_FE` and the delivery.
-/

namespace FE

variable (Q : Code) {n : Bool → ℕ} (V : (p : Bool) → CompiledCircuit (n p)) (κ : ℕ)

/-- The wires of the registers `M_p` that the simulator keeps: `⟨p, a, x⟩` is the partner of the
ciphertext wire `data p a x` (Protocol 7.2, step 1: "For each `p ∈ {0,1}`, prepare
`w_{p,0} ℓ_code` EPR pairs in registers `(M_p, ρ̃_{p,0})`"). -/
abbrev MWire : Type := Σ p : Bool, Fin (V p).width × Fin Q.len

/-- The wires held by the simulator for a corrupted `P_c`: the register `D_c` (`n c` qubits,
step 1(a)), the storage wires of the simulated trusted party, and the registers `M_p`. -/
abbrev SimW (c : Bool) : Type := Fin (n c) ⊕ (SWire Q V ⊕ MWire Q V)

variable {Q V}

/-- The keys of the simulated trusted party at the start: uniform on the blocks `L̃_i` sent to
the adversary and on the traps, and the identity on the ciphertext wires ("Set `Q_{p,0} := I`")
and on the wires that the simulator does not use (the blocks `L̃_i` of the honest invocation). -/
def simKeyOK (c : Bool) (k : Pad (SWire Q V)) : Prop :=
  ∀ w : SWire Q V,
    (match w with
      | SWire.data _ _ _ => True
      | SWire.epr p _ _ => p = !c
      | _ => False) → k w = (false, false)

/-- The state of a wire of the simulated storage that is not part of an EPR pair: the traps as
in the inventory of `Π_FE`, and `|0⟩` on the unused blocks. -/
def simFactor (c : Bool) (w : SWire Q V) (x x' : Bool) : ℂ :=
  match w with
  | SWire.epr p _ _ => if p = !c then (if x = false ∧ x' = false then 1 else 0) else 1
  | _ => trapFactor Q V w x x'

variable (Q V)

/-- **The simulator's registers before padding** (Protocol 7.2, step 1): for each `i ∈ [ℓ_c]` an
EPR pair `(L_i, D_i)` with `QECC.Enc` applied to `L_i`; for each `p` the EPR pairs
`(M_p, ρ̃_{p,0})`; and the traps of the simulated trusted party. -/
def simBase (c : Bool) : Matrix (SimW Q V c → Bool) (SimW Q V c → Bool) ℂ :=
  fun u u' =>
    (∏ i : Fin (n c),
      (Q.enc (fun x => u (Sum.inr (Sum.inl (SWire.epr c i x)))) (u (Sum.inl i)) /
          (Real.sqrt 2 : ℂ)) *
        star (Q.enc (fun x => u' (Sum.inr (Sum.inl (SWire.epr c i x)))) (u' (Sum.inl i)) /
          (Real.sqrt 2 : ℂ))) *
    (∏ m : MWire Q V,
      if u (Sum.inr (Sum.inr m)) = u (Sum.inr (Sum.inl (SWire.data m.1 m.2.1 m.2.2))) ∧
          u' (Sum.inr (Sum.inr m)) = u' (Sum.inr (Sum.inl (SWire.data m.1 m.2.1 m.2.2)))
        then (1 / 2 : ℂ) else 0) *
    ∏ w : SWire Q V, simFactor c w (u (Sum.inr (Sum.inl w))) (u' (Sum.inr (Sum.inl w)))

/-- **The simulator's initial classical state and registers**: a uniform key among those of
`simKeyOK`, and the registers padded with it (step 1(a): "sample an independent uniform
`F_i ∈ P^{⊗ℓ_code}`. Apply `QECC.Enc` and then `F_i` to `L_i`"; the traps are padded as in the
protocol). -/
def simInventory (c : Bool) (s : TState κ Q V) :
    Matrix (SimW Q V c → Bool) (SimW Q V c → Bool) ℂ :=
  open Classical in
  if s = initState κ Q V s.key ∧ simKeyOK c s.key then
    ((Fintype.card {k : Pad (SWire Q V) // simKeyOK c k} : ℂ))⁻¹ •
      sandwich
        (pauliOp (fun w : SimW Q V c =>
          match w with
          | Sum.inr (Sum.inl w') => s.key w'
          | _ => (false, false)))
        (simBase Q V c)
  else 0

/-- **The gates that the simulator applies to the registers it keeps**, at the end of round `r`:

* after the input-encoding round of the corrupted party (step 1(b)): "Receive the reported
  teleportation labels `P_i ∈ {I, X, Z, XZ}`. Apply `P_i†` to each `D_i`";
* at each physical coordinate of `Π_gate` (step 2(a)): "Apply `U*` to the corresponding qubits of
  `M_p`, where `U*` is the entrywise complex conjugate of `U` in the computational basis". -/
def simOp (c : Bool) (r : ℕ) (s : TState κ Q V) :
    Matrix (SimW Q V c → Bool) (SimW Q V c → Bool) ℂ :=
  match stepAt Q V r with
  | some (Step.encode p) =>
      if p = c then
        (pauliOp (fun w : SimW Q V c =>
          match w with
          | Sum.inl i => s.lab c i
          | _ => (false, false))).conjTranspose
      else 1
  | some (Step.gateA p t pass x) =>
      (((physGate s p t pass x).map
        (fun a => (Sum.inr (Sum.inr ⟨p, a, x⟩) : SimW Q V c))).op).map star
  | _ => 1

/-- **The protocol executed inside the simulator** for a corrupted `P_c` (steps 1–2 of
Protocol 7.2): the simulated trusted party runs the program of `Π_FE` in the mode `some c`, the
simulated honest party runs its steps of `Π_FE`, on the simulator's registers. Its last round
(the release) is not used: the simulator's delivery is step 4. -/
def simProtocol (c : Bool) : StorageProtocol (n false) (n true) :=
  build Q V κ (some c) (SimW Q V c) (fun w => Sum.inr (Sum.inl w)) (simInventory Q V κ c)
    (simOp Q V κ c)

/-- The simulator's memory between its two operations: the classical state of the simulated
trusted party and honest party, the private wires of the two (simulated) exchange parties, the
simulated storage with the registers `M_p`, and the adversary's register. -/
abbrev SimMem (ε : Type) : Type :=
  (TState κ Q V × Option Bool) ×
    (Bits (pw n false) × Bits (pw n true) × (SWire Q V ⊕ MWire Q V → Bool)) × ε

variable {Q V κ}

/-- A global basis string of the simulator's execution, from the content of `D_c`, of the other
registers and of the adversary's register. -/
def glue {c : Bool} {ε : Type} (d : Bits (n c))
    (g : Bits (pw n false) × Bits (pw n true) × (SWire Q V ⊕ MWire Q V → Bool)) (e : ε) :
    Wires (pw n false) (pw n true) (SimW Q V c) × ε :=
  ((g.1, g.2.1, Sum.elim d g.2.2), e)

/-- **Step 3, no identification**: "Otherwise, send `D_c` to `F_FE`". The submitted register is
`D_c`; everything else is kept. -/
def simSubmit {c : Bool} {ε : Type}
    (σ : TState κ Q V × Option Bool →
      Matrix (Wires (pw n false) (pw n true) (SimW Q V c) × ε)
        (Wires (pw n false) (pw n true) (SimW Q V c) × ε) ℂ) :
    Matrix (Bits (n c) × SimMem Q V κ ε) (Bits (n c) × SimMem Q V κ ε) ℂ :=
  fun x x' =>
    if x.2.1 = x'.2.1 ∧ x.2.1.1.ident = none then
      σ x.2.1 (glue x.1 x.2.2.1 x.2.2.2) (glue x'.1 x'.2.2.1 x'.2.2.2)
    else 0

/-- **Step 3, identification**: "If a party was identified, send `abort` to `F_FE` and proceed to
Step 5." (`D_c` is discarded.) -/
def simAbort {c : Bool} {ε : Type}
    (σ : TState κ Q V × Option Bool →
      Matrix (Wires (pw n false) (pw n true) (SimW Q V c) × ε)
        (Wires (pw n false) (pw n true) (SimW Q V c) × ε) ℂ) :
    Matrix (SimMem Q V κ ε) (SimMem Q V κ ε) ℂ :=
  fun x x' =>
    if x.1 = x'.1 ∧ x.1.1.ident ≠ none then
      ∑ d : Bits (n c), σ x.1 (glue d x.2.1 x.2.2) (glue d x'.2.1 x'.2.2)
    else 0

/-- The private wires of the two exchange parties from those of the honest party and those of
the corrupted party `P_c`. -/
def join : (c : Bool) → Bits (pw n (!c)) → Bits (pw n c) → Bits (pw n false) × Bits (pw n true)
  | false, ah, b => (b, ah)
  | true, ah, b => (ah, b)

/-- **Step 5 after `abort`**: the adversary's last action, with no final delivery, and its output
register. `lastAct m msg` is the adversary's action in the last round on `m` slots and message
`msg`, summed over its replies. -/
def simFinalAbort (c : Bool) {ε : Type} [Fintype ε]
    (lastAct : (m : ℕ) → Msg →
      Matrix ((Bits (pw n c) × Bits m) × ε) ((Bits (pw n c) × Bits m) × ε) ℂ →
      Matrix ((Bits (pw n c) × Bits m) × ε) ((Bits (pw n c) × Bits m) × ε) ℂ)
    (Y : Matrix (SimMem Q V κ ε) (SimMem Q V κ ε) ℂ) : Matrix ε ε ℂ :=
  fun e e' =>
    ∑ y : TState κ Q V × Option Bool, ∑ ah : Bits (pw n (!c)),
      ∑ z : SWire Q V ⊕ MWire Q V → Bool, ∑ b : Bits (pw n c), ∑ u : Bits 0,
        lastAct 0 Msg.idle
          (fun g g' =>
            Y (y, ((join c ah g.1.1).1, (join c ah g.1.1).2, z), g.2)
              (y, ((join c ah g'.1.1).1, (join c ah g'.1.1).2, z), g'.2))
          ((b, u), e) ((b, u), e')

/-- The wire of `M_p` that is the partner of physical qubit `x` of the `k`-th output block. -/
def mOut (p : Bool) (kx : Fin (n p) × Fin Q.len) : SWire Q V ⊕ MWire Q V :=
  Sum.inr ⟨p, (V p).out kx.1, kx.2⟩

/-- **Steps 4–5 after receiving `(d, J)` from `F_FE`**, for the ciphertext of the
`p`-verification (`p := h` if `d = acc`, `p := c` if `d = rej`): "Encode `J` using
`QECC.Enc^{⊗w_{p,out}}` and teleport it by Bell-measuring the encoded register with `M_p`. Let
`P` be the resulting teleportation Pauli. Update the current key record by
`Q_{p,out} ← Q_{p,out} P`, and send `(d, ρ̃_{p,out}, Q_{p,out})` to `A`", then "Run `A`'s final
channel and output its register `O_A`. Discard the simulator's remaining registers."

The Bell outcome `P` (labels `(x, z)` for every physical qubit of the output blocks) stands for
the Bell vector `(X^x Z^z ⊗ 1)|Φ⁺⟩` on (encoded qubit, its partner in `M_p`). -/
def simFinal (c p d : Bool) {ε : Type} [Fintype ε]
    (lastAct : (m : ℕ) → Msg →
      Matrix ((Bits (pw n c) × Bits m) × ε) ((Bits (pw n c) × Bits m) × ε) ℂ →
      Matrix ((Bits (pw n c) × Bits m) × ε) ((Bits (pw n c) × Bits m) × ε) ℂ)
    (Y : Matrix (Bits (n p) × SimMem Q V κ ε) (Bits (n p) × SimMem Q V κ ε) ℂ) : Matrix ε ε ℂ :=
  let slots : List (SWire Q V) := outSlots p
  let sl : Fin slots.length → SWire Q V ⊕ MWire Q V := fun i => Sum.inl (slots.get i)
  -- the amplitude of the Bell outcome `P` against `QECC.Enc^{⊗n_p}|j⟩` and the content of `M_p`
  let bell : Pad (Fin (n p) × Fin Q.len) → Bits (n p) → (SWire Q V ⊕ MWire Q V → Bool) → ℂ :=
    fun P j z =>
      (1 / (Real.sqrt 2 : ℂ)) ^ (n p * Q.len) *
        (-1 : ℂ) ^ (Finset.univ.filter (fun kx => (P kx).2 = true ∧ z (mOut p kx) = true)).card *
        Q.encPow (Fin (n p)) (fun kx => xor (z (mOut p kx)) (P kx).1) j
  fun e e' =>
    ∑ y : TState κ Q V × Option Bool, ∑ P : Pad (Fin (n p) × Fin Q.len),
      ∑ b : Bits (pw n c), ∑ u : Bits slots.length,
        lastAct slots.length
          (Msg.deliver d
            ((List.finRange (n p)).flatMap fun k => (List.finRange Q.len).map fun x =>
              (xor (y.1.key (SWire.data p ((V p).out k) x)).1 (P (k, x)).1,
                xor (y.1.key (SWire.data p ((V p).out k) x)).2 (P (k, x)).2)))
          (fun g g' =>
            ∑ ah : Bits (pw n (!c)), ∑ z : SWire Q V ⊕ MWire Q V → Bool,
              ∑ z' : SWire Q V ⊕ MWire Q V → Bool, ∑ j : Bits (n p), ∑ j' : Bits (n p),
                if readSlots sl z = g.1.2 ∧ readSlots sl z' = g'.1.2 ∧
                    (∀ w, w ∉ Set.range sl → w ∉ Set.range (mOut (Q := Q) (V := V) p) →
                      z w = z' w) then
                  bell P j z *
                    Y (j, (y, ((join c ah g.1.1).1, (join c ah g.1.1).2, z), g.2))
                      (j', (y, ((join c ah g'.1.1).1, (join c ah g'.1.1).2, z'), g'.2)) *
                    star (bell P j' z')
                else 0)
          ((b, u), e) ((b, u), e')

end FE

open FE

variable (κ : ℕ) (Q : Code) {n : Bool → ℕ} (V : (p : Bool) → CompiledCircuit (n p))

/-- **The simulator `Sim_A` of Protocol 7.2 for an adversary `A` controlling `P₁`** (the honest
party is `P₀`).

* Its first operation runs steps 1–2: the execution of `simProtocol true` against `A`, on the
  adversary's input `I₁ E` (the simulated honest party has no input), for all rounds but the
  release. If a party was identified it sends `abort`; otherwise it submits `D₁`.
* `finAcc`: on `(acc, J₀)` it teleports `J₀` into the ciphertext of the `0`-verification and
  delivers it to `A`; `finRej`: on `(rej, J₁)` the same with the ciphertext of the
  `1`-verification; `finAbort`: no delivery. Each ends with `A`'s last action. -/
def simulator1 {ε : Type} [Fintype ε] [DecidableEq ε]
    (A : (fairExchange κ Q V).Adversary1 ε) : Simulator1 (n false) (n true) ε :=
  let run : Matrix (Bits (n true) × ε) (Bits (n true) × ε) ℂ →
      TState κ Q V × Option Bool →
        Matrix (Wires (pw n false) (pw n true) (SimW Q V true) × ε)
          (Wires (pw n false) (pw n true) (SimW Q V true) × ε) ℂ :=
    fun X =>
      (simProtocol Q V κ true).realState0 (ε := ε) ⟨A.act⟩
        (fun g g' =>
          if (∀ i, g.1 i = false) ∧ (∀ i, g'.1 i = false) then X (g.2.1, g.2.2) (g'.2.1, g'.2.2)
          else 0)
        ((plan Q V).length - 1)
  let lastAct : (m : ℕ) → Msg →
      Matrix ((Bits (pw n true) × Bits m) × ε) ((Bits (pw n true) × Bits m) × ε) ℂ →
      Matrix ((Bits (pw n true) × Bits m) × ε) ((Bits (pw n true) × Bits m) × ε) ℂ :=
    fun m msg Z => ∑' rep : List Bool, A.act (plan Q V).length m msg rep Z
  { S := SimMem Q V κ ε
    decEqS := Classical.decEq _
    abort := fun X => simAbort (run X)
    submit := fun X => simSubmit (run X)
    finAbort := simFinalAbort true lastAct
    finAcc := simFinal true false true lastAct
    finRej := simFinal true true false lastAct }

/-- **The simulator `Sim_A` of Protocol 7.2 for an adversary `A` controlling `P₀`** (the honest
party is `P₁`). -/
def simulator0 {ε : Type} [Fintype ε] [DecidableEq ε]
    (A : (fairExchange κ Q V).Adversary0 ε) : Simulator0 (n false) (n true) ε :=
  let run : Matrix (Bits (n false) × ε) (Bits (n false) × ε) ℂ →
      TState κ Q V × Option Bool →
        Matrix (Wires (pw n false) (pw n true) (SimW Q V false) × ε)
          (Wires (pw n false) (pw n true) (SimW Q V false) × ε) ℂ :=
    fun X =>
      (simProtocol Q V κ false).realState1 (ε := ε) ⟨A.act⟩
        (fun g g' =>
          if (∀ i, g.2.1 i = false) ∧ (∀ i, g'.2.1 i = false) then X (g.1, g.2.2) (g'.1, g'.2.2)
          else 0)
        ((plan Q V).length - 1)
  let lastAct : (m : ℕ) → Msg →
      Matrix ((Bits (pw n false) × Bits m) × ε) ((Bits (pw n false) × Bits m) × ε) ℂ →
      Matrix ((Bits (pw n false) × Bits m) × ε) ((Bits (pw n false) × Bits m) × ε) ℂ :=
    fun m msg Z => ∑' rep : List Bool, A.act (plan Q V).length m msg rep Z
  { S := SimMem Q V κ ε
    decEqS := Classical.decEq _
    abort := fun X => simAbort (run X)
    submit := fun X => simSubmit (run X)
    finAbort := simFinalAbort false lastAct
    finAcc := simFinal false true true lastAct
    finRej := simFinal false false false lastAct }

end QFairEx


