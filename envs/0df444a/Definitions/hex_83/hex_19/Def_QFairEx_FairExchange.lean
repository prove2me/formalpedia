-- Prove2me | Definitions.hex_83.hex_19.Def_QFairEx_FairExchange
-- name    : QFairEx_FairExchange
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T19:14:30.98919+00:00
-- url     : https://prove2.me/theorems/8319892c-a6e1-5144-acca-ca0387dcd057
-- title:
--   The fair-exchange protocol $\Pi_{FE}$ of Protocol 6.10: honest parties, trusted inventory, the protocol
-- statement:
--   **The protocol $\Pi_{FE}$ (Protocol 6.10)** as a protocol with a classical trusted party with quantum storage.
--
--   **Honest exchange parties** (`honestStep`). $P_b$ has its input register, a register for its output on `rej` and one for its output on `acc`, the last two initially $|0\dots0\rangle$ (so that a party that receives no final delivery outputs $(\mathrm{rej},|0^{n_b}\rangle)$, "Round bound and default outputs"). On each message:
--   - *encode* (Protocol 6.6, step 2): apply $F_i^\dagger$ and $\mathsf{QECC.Dec}$ to each lent block $\tilde L_i$, Bell-measure the $i$-th input qubit with the decoded qubit, and report the teleportation Paulis $P_i$;
--   - *eval* (Protocol 6.7, step 1(b)): "applies $U$ to each of the three registers, then applies $R$ in the transmitted order";
--   - *check* (step 1(e)): "applies $U^\dagger$ to each register in both pairs. It measures the first pair in the computational basis and the second in the Hadamard basis", and reports $(m_0,m_+)$;
--   - *measure* (Protocol 6.8, step 1(b)): measure both qubits and report the outcomes;
--   - *deliver* (Protocol 6.10, step 5): $\rho_{p,out}:=\mathsf{QECC.Dec}^{\otimes w_{p,out}}\big(\mathsf{OTP}^{-1}_{Q_{p,out}}(\tilde\rho_{p,out})\big)$, placed in the output register for the received decision.
--
--   **Trusted inventory** (`inventory`, §6.1): one EPR pair per input qubit with both halves encoded; the encoding of the auxiliary state $\omega_p$ of each verification circuit; $|0\rangle$ and $|+\rangle$ trap qubits; all under independent uniform Pauli pads whose keys are in the trusted party's initial state.
--
--   **The protocol** (`fairExchange κ Q V`): the schedule and the trusted party's program of the companion definition, with these honest steps and this inventory; the trusted party applies no operation to its storage. Its number of rounds is $3+\ell_{code}(4g_0+m_0+4g_1+m_1)$; a round of this model is two rounds of the paper, within the public bound $T_{FE}=10+10\,\ell_{code}(g_0+g_1+m_0+m_1)$.
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), §6.1 p.33 (resources available before the protocol starts), Protocols 6.6–6.10 (pp.36–43), "Round bound and default outputs" (p.43)

import Mathlib
import Definitions.hex_63.hex_cc.Def_QFairEx_FairExchangeTrusted

set_option autoImplicit false

noncomputable section

namespace QFairEx

open InvariantMoneySecurity.Decomposition (Bits)

/-!
# The fair-exchange protocol `Π_FE` (Protocol 6.10)

Chung, Lee, Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of
2026-11-02, sha256 0099b883…), §6.1 (trusted inventory, p.33), Protocols 6.6–6.10 (pp.36–43) and
"Round bound and default outputs" (p.43): the steps of the honest exchange parties, the trusted
inventory, and the protocol as a `StorageProtocol`.
-/

namespace FE

/-! ### The honest exchange parties -/

/-- The number of private wires of `P_b`: its input register (`n b` wires), a register for its
output on `rej` (`n b` wires) and a register for its output on `acc` (`n (!b)` wires). The last
two start in `|0…0⟩`; an honest party that receives no final delivery outputs `(rej, |0…0⟩)`
("Round bound and default outputs", p.43). -/
def pw (n : Bool → ℕ) (b : Bool) : ℕ := n b + (n b + n (!b))

/-- The input wires of `P_b`. -/
def inW (n : Bool → ℕ) (b : Bool) : Fin (n b) → Fin (pw n b) := fun k => Fin.castAdd _ k

/-- The wires of `P_b` that hold its output on `rej`. -/
def rejW (n : Bool → ℕ) (b : Bool) : Fin (n b) → Fin (pw n b) :=
  fun k => Fin.natAdd (n b) (Fin.castAdd _ k)

/-- The wires of `P_b` that hold its output on `acc`. -/
def accW (n : Bool → ℕ) (b : Bool) : Fin (n (!b)) → Fin (pw n b) :=
  fun k => Fin.natAdd (n b) (Fin.natAdd (n b) k)

/-- An operation `X ↦ K X K†` on the lent slots, the identity on the private wires. -/
def onSlots {p m : ℕ} (K : Matrix (Bits m) (Bits m) ℂ)
    (X : Matrix (Bits p × Bits m) (Bits p × Bits m) ℂ) :
    Matrix (Bits p × Bits m) (Bits p × Bits m) ℂ :=
  fun g g' => ∑ v : Bits m, ∑ v' : Bits m, K g.2 v * X (g.1, v) (g'.1, v') * star (K g'.2 v')

variable (Q : Code)

/-- Block `j` of a register of slots that holds blocks of `ℓ_code` qubits one after the other
(slots that do not exist read `false`). -/
def blockOf {m : ℕ} (u : Bits m) (j : ℕ) : Bits Q.len :=
  fun i => if h : j * Q.len + i.val < m then u ⟨j * Q.len + i.val, h⟩ else false

/-- `QECC.Dec^{⊗k}` applied to the first `k` blocks of a register of `m` slots; the other slots
are traced out. -/
def decSlots (k m : ℕ) (Y : Matrix (Bits m) (Bits m) ℂ) : Matrix (Bits k) (Bits k) ℂ :=
  fun o o' => ∑ d : Fin k → Q.DecIdx, ∑ u : Bits m, ∑ u' : Bits m,
    if (∀ s : Fin m, k * Q.len ≤ s.val → u s = u' s) then
      (∏ j : Fin k, Q.decK (d j) (o j) (blockOf Q u j.val)) * Y u u' *
        star (∏ j : Fin k, Q.decK (d j) (o' j) (blockOf Q u' j.val))
    else 0

/-- Removing the pad `F` (given in slot order): `Y ↦ F† Y F`. -/
def unpad {m : ℕ} (F : List (Bool × Bool)) (Y : Matrix (Bits m) (Bits m) ℂ) :
    Matrix (Bits m) (Bits m) ℂ :=
  sandwich (pauliOp (padOfList m F)).conjTranspose Y

variable {n : Bool → ℕ}

/-- **Protocol 6.6, step 2** for the sender `P_b`, on the branch where the reported teleportation
labels are `lab`: apply `F_i†` and `QECC.Dec` to each lent block `L̃_i`, obtaining a qubit `L_i`,
and Bell-measure the `i`-th input qubit together with `L_i`. The label `(x, z)` stands for the
Bell vector `(X^x Z^z ⊗ 1)|Φ⁺⟩` on (input qubit, `L_i`), for which the retained half carries
`X^x Z^z` applied to the input. The measured input wires and the slots are left in `|0…0⟩`. -/
def teleStep (b : Bool) (m : ℕ) (F : List (Bool × Bool)) (lab : Fin (n b) → Bool × Bool)
    (X : Matrix (Bits (pw n b) × Bits m) (Bits (pw n b) × Bits m) ℂ) :
    Matrix (Bits (pw n b) × Bits m) (Bits (pw n b) × Bits m) ℂ :=
  fun g g' =>
    if (∀ s, g.2 s = false) ∧ (∀ s, g'.2 s = false) ∧
        (∀ i, g.1 (inW n b i) = false) ∧ (∀ i, g'.1 (inW n b i) = false) then
      (1 / 2 : ℂ) ^ (n b) * ∑ l : Bits (n b), ∑ l' : Bits (n b),
        (-1 : ℂ) ^ ((Finset.univ.filter (fun i => (lab i).2 = true ∧ l i = true)).card +
            (Finset.univ.filter (fun i => (lab i).2 = true ∧ l' i = true)).card) *
          decSlots Q (n b) m
            (unpad F (fun v v' =>
              X (writeSlots (inW n b) g.1 (fun i => xor (l i) (lab i).1), v)
                (writeSlots (inW n b) g'.1 (fun i => xor (l' i) (lab i).1), v'))) l l'
    else 0

/-- **Protocol 6.10, step 5** for a recipient: remove the pad `K` from the lent ciphertext, apply
`QECC.Dec^{⊗k}` and place the result on the private wires `out` (their previous content is
discarded); the slots are left in `|0…0⟩`. -/
def deliverStep {p k : ℕ} (out : Fin k → Fin p) (m : ℕ) (K : List (Bool × Bool))
    (X : Matrix (Bits p × Bits m) (Bits p × Bits m) ℂ) :
    Matrix (Bits p × Bits m) (Bits p × Bits m) ℂ :=
  fun g g' =>
    if (∀ s, g.2 s = false) ∧ (∀ s, g'.2 s = false) then
      ∑ o : Bits k,
        decSlots Q k m
          (unpad K (fun v v' => X (writeSlots out g.1 o, v) (writeSlots out g'.1 o, v')))
          (g.1 ∘ out) (g'.1 ∘ out)
    else 0

/-- **The step of the honest party `P_b`** when it is lent `m` slots: a cq-instrument with
classical input (its memory, the message) and classical output (its new memory, its reply). Its
memory is the decision it has received, if any; replies are bit strings.

* `idle`, `bcast`: nothing.
* `encode F`: Protocol 6.6, step 2; the reply is the list of the labels `(x_i, z_i)`.
* `eval b U R`: Protocol 6.7, step 1(b): "applies `U` to each of the three registers, then
  applies `R` in the transmitted order".
* `check b U`: Protocol 6.7, step 1(e): "applies `U†` to each register in both pairs. It measures
  the first pair in the computational basis and the second in the Hadamard basis"; the reply is
  `(m₀, m₊)`.
* `measure`: Protocol 6.8, step 1(b); the reply is the outcome string.
* `deliver d K`: Protocol 6.10, step 5. -/
def honestStep (b : Bool) (m : ℕ) (km : Option Bool × Msg) (kr : Option Bool × List Bool)
    (X : Matrix (Bits (pw n b) × Bits m) (Bits (pw n b) × Bits m) ℂ) :
    Matrix (Bits (pw n b) × Bits m) (Bits (pw n b) × Bits m) ℂ :=
  match km.2 with
  | Msg.idle => if kr = (km.1, []) then X else 0
  | Msg.bcast _ => if kr = (km.1, []) then X else 0
  | Msg.encode F =>
      if kr.1 = km.1 ∧ kr.2.length = 2 * n b then
        teleStep Q b m F (fun i => (bitOf kr.2 (2 * i.val), bitOf kr.2 (2 * i.val + 1))) X
      else 0
  | Msg.eval _ U R =>
      if kr = (km.1, []) then
        onSlots (pauliOp (padOfList m R) * gateAt m (2 * (m / 3)) U * gateAt m (m / 3) U *
          gateAt m 0 U) X
      else 0
  | Msg.check _ U =>
      if kr.1 = km.1 ∧ kr.2.length = m then
        onSlots (basisProj (fun s : Fin m => bitOf kr.2 s.val) *
          hadOp (fun s : Fin m => 2 * (m / 4) ≤ s.val) *
          ((List.range 4).map fun q => (gateAt m (q * (m / 4)) U).conjTranspose).prod) X
      else 0
  | Msg.measure =>
      if kr.1 = km.1 ∧ kr.2.length = m then
        onSlots (basisProj (fun s : Fin m => bitOf kr.2 s.val)) X
      else 0
  | Msg.deliver d K =>
      if kr = (some d, []) then
        (if d then deliverStep Q (accW n b) m K X else deliverStep Q (rejW n b) m K X)
      else 0

/-! ### The trusted inventory -/

variable (V : (p : Bool) → CompiledCircuit (n p))

/-- The amplitude of `(QECC.Enc ⊗ QECC.Enc)|Φ⁺⟩` on a pair of blocks. -/
def encEPR (a b : Bits Q.len) : ℂ := (∑ q : Bool, Q.enc a q * Q.enc b q) / (Real.sqrt 2 : ℂ)

/-- The state of an unpadded trap wire: `|0⟩⟨0|` for the `|0⟩` traps and `|+⟩⟨+|` for the `|+⟩`
traps (the factor is `1` for the wires that are not traps). -/
def trapFactor (w : SWire Q V) (x x' : Bool) : ℂ :=
  match w with
  | SWire.gtrap _ _ _ _ _ kind =>
      if kind = 0 ∨ kind = 2 then (if x = false ∧ x' = false then 1 else 0) else 1 / 2
  | SWire.mtrap _ _ _ => if x = false ∧ x' = false then 1 else 0
  | _ => 1

/-- **The trusted inventory before padding** (§6.1, "Resources available before the protocol
starts"): for every input qubit an EPR pair with both halves encoded (item 1); the encoding of the
auxiliary state `ω_p` of each verification circuit (item 2); the `|0⟩` and `|+⟩` trap qubits
(item 3). -/
def baseState : Matrix (SWire Q V → Bool) (SWire Q V → Bool) ℂ :=
  fun u u' =>
    (∏ p : Bool, ∏ i : Fin (n p),
      encEPR Q (fun c => u (SWire.epr p i c)) (fun c => u (SWire.data p (inLabel p i) c)) *
        star (encEPR Q (fun c => u' (SWire.epr p i c))
          (fun c => u' (SWire.data p (inLabel p i) c)))) *
    (∏ p : Bool,
      sandwich (Q.encPow (Fin (V p).aux)) (V p).ω
        (fun jc => u (SWire.data p (Fin.natAdd (n p) jc.1) jc.2))
        (fun jc => u' (SWire.data p (Fin.natAdd (n p) jc.1) jc.2))) *
    ∏ w : SWire Q V, trapFactor Q V w (u w) (u' w)

variable (κ : ℕ)

/-- **The trusted inventory**: a uniform Pauli key for every storage wire, recorded in the
trusted party's initial state, and the inventory padded with it ("independently Pauli-padded";
the pads "are independent and uniform, and CTQS holds their keys privately"). -/
def inventory (s : TState κ Q V) : Matrix (SWire Q V → Bool) (SWire Q V → Bool) ℂ :=
  if s = initState κ Q V s.key then
    ((1 / 4 : ℂ) ^ Fintype.card (SWire Q V)) • sandwich (pauliOp s.key) (baseState Q V)
  else 0

/-! ### The protocol -/

/-- The protocol run by the trusted party's program in the given mode, with storage wires `W`
containing the wires `SWire` through `emb`, inventory `inv` and trusted operation `op`. -/
def build (mode : Option Bool) (W : Type) [Fintype W] [DecidableEq W] (emb : SWire Q V → W)
    (inv : TState κ Q V → Matrix (W → Bool) (W → Bool) ℂ)
    (op : ℕ → TState κ Q V → Matrix (W → Bool) (W → Bool) ℂ) :
    StorageProtocol (n false) (n true) where
  p0 := pw n false
  p1 := pw n true
  W := W
  C := TState κ Q V
  K0 := Option Bool
  K1 := Option Bool
  Msg0 := Msg
  Msg1 := Msg
  Rep0 := List Bool
  Rep1 := List Bool
  rounds := (plan Q V).length
  inventory := inv
  init0 := none
  init1 := none
  ttpOp := op
  ttpSend := fun r s =>
    pushUniform (fun ω : Coin V =>
      ((send mode r s ω).1, (send mode r s ω).2.1,
        ((send mode r s ω).2.2.1.map emb, (send mode r s ω).2.2.2.map emb)))
  step0 := fun _ m => honestStep Q false m
  step1 := fun _ m => honestStep Q true m
  ttpRecv := fun r x => pushUniform (fun u : Bool => recv mode r x.1 x.2 u)
  dec0 := fun k => k == some true
  dec1 := fun k => k == some true
  outAcc0 := accW n false
  outRej0 := rejW n false
  outAcc1 := accW n true
  outRej1 := rejW n true
  inWire0 := inW n false
  inWire1 := inW n true

end FE

/-- **The fair-exchange protocol `Π_FE`** (Protocol 6.10) for security parameter `κ`, code `Q`
and compiled verification circuits `V false = Ver₀`, `V true = Ver₁`.

The number of rounds is `3 + ℓ_code (4 g₀ + m₀ + 4 g₁ + m₁)`; a round of this model is two rounds
of the paper, so this is within the public bound `T_FE = 10 + 10 ℓ_code (g₀ + g₁ + m₀ + m₁)`. -/
def fairExchange (κ : ℕ) (Q : Code) {n : Bool → ℕ} (V : (p : Bool) → CompiledCircuit (n p)) :
    StorageProtocol (n false) (n true) :=
  FE.build Q V κ none (FE.SWire Q V) id (FE.inventory Q V κ) (fun _ _ => 1)

end QFairEx


