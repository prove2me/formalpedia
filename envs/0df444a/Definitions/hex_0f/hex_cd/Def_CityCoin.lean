-- Prove2me | Definitions.hex_0f.hex_cd.Def_CityCoin
-- name    : CityCoin
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-02T02:13:38.161893+00:00
-- url     : https://prove2.me/theorems/0fcd5708-4c71-500f-9fa6-f69f5d60b0b2
-- title:
--   Commitments, Blum coin flipping and fail-stop coin-flipping protocols
-- statement:
--   Uniform probability on finite types; PRG advantage; two-message bit commitments $\mathrm{com}(k,b,\rho)$ with hiding advantage `advHide` and the rewinding binding reduction `bindBreak`/`advBind`; Naor's commitment $G(s)$ / $G(s)+k$ with hiding reductions `naorRed`; Blum's coin flip; two-party $r$-message coin-flipping protocols with backup outputs `outA`/`outB`, fail-stop adversaries (abort rules from own coins and transcript), biases `biasA`/`biasB`, and Cleve's explicit attacks `attV`, `attW`, `attStart`.
-- source:
--   Cleve, Limits on the Security of Coin Flips when Half the Processors Are Faulty, STOC 1986, https://doi.org/10.1145/12130.12168; Naor, Bit Commitment Using Pseudorandomness, J. Cryptology 4(2), 1991, https://doi.org/10.1007/BF00196774; Blum, Coin Flipping by Telephone, CRYPTO 1981, https://www.iacr.org/cryptodb/data/paper.php?pubkey=917

import Mathlib

/-!
# Commitments and coin flipping (Naor 1991, Blum 1981, Cleve 1986)

* Naor's bit commitment from a generator `G : S → V` (`V` a finite additive group): the
  receiver sends a uniform key `k : V`, the committer sends `G s` (bit `0`) or `G s + k`
  (bit `1`).
* Blum's coin flip from any two-message commitment scheme `com : K → Bool → ρ → C`.
* Two-party `r`-message coin-flipping protocols with fail-stop adversaries (Cleve).

All randomness is uniform over finite types. Computational statements are given through
explicit reductions fixed in this file, before any scheme or adversary.
-/

namespace CityCoin

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- A randomized distinguisher with (nonempty) coins `C` for inputs of type `I`. -/
structure Dist (I : Type) where
  C : Type
  [fintypeC : Fintype C]
  [nonemptyC : Nonempty C]
  run : C → I → Bool

attribute [instance] Dist.fintypeC Dist.nonemptyC

/-! ## Pseudorandom generators -/

/-- PRG advantage of `D` against `G : S → V`: acceptance on `G s` (uniform seed `s`) versus
acceptance on a uniform `u : V`. -/
noncomputable def advPRG {S V : Type} [Fintype S] [Fintype V] (G : S → V) (D : Dist V) : ℝ :=
  |prob (fun w : D.C × S => D.run w.1 (G w.2) = true) -
    prob (fun w : D.C × V => D.run w.1 w.2 = true)|

/-! ## Two-message bit commitments -/

/-- A two-message bit-commitment scheme: the receiver sends a key `k : K`, the committer
with bit `b` and coins `ρ` sends `com k b ρ : C`, and opens by revealing `(b, ρ)`. An opening
`(b, ρ)` of `c` is valid iff `com k b ρ = c`. The honest receiver samples `k` uniformly. -/
structure Commit where
  K : Type
  [fintypeK : Fintype K]
  [nonemptyK : Nonempty K]
  ρ : Type
  [fintypeρ : Fintype ρ]
  [nonemptyρ : Nonempty ρ]
  C : Type
  com : K → Bool → ρ → C

attribute [instance] Commit.fintypeK Commit.nonemptyK Commit.fintypeρ Commit.nonemptyρ

/-- A (possibly malicious) receiver against hiding: coins `Ω`, a key choice, and a guess
for the committed bit computed from its coins and the commitment. -/
structure Receiver (Cm : Commit) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  key : Ω → Cm.K
  guess : Ω → Cm.C → Bool

attribute [instance] Receiver.fintypeΩ Receiver.nonemptyΩ

/-- Hiding advantage: acceptance on commitments to `0` versus commitments to `1`. -/
noncomputable def advHide (Cm : Commit) (A : Receiver Cm) : ℝ :=
  |prob (fun w : A.Ω × Cm.ρ => A.guess w.1 (Cm.com (A.key w.1) false w.2) = true) -
    prob (fun w : A.Ω × Cm.ρ => A.guess w.1 (Cm.com (A.key w.1) true w.2) = true)|

/-- A (possibly malicious) committer for Blum's coin flip: coins `Ω`; on key `k` it sends
`c Ω k`; after seeing the receiver's bit `b` it either aborts (`none`) or claims an opening
`(a, ρ)`. -/
structure Committer (Cm : Commit) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  c : Ω → Cm.K → Cm.C
  reveal : Ω → Cm.K → Bool → Option (Bool × Cm.ρ)

attribute [instance] Committer.fintypeΩ Committer.nonemptyΩ

/-- `o` is a valid opening of `c` under key `k`, to the bit `a`. -/
def ValidOpen (Cm : Commit) (k : Cm.K) (c : Cm.C) (o : Option (Bool × Cm.ρ)) (a : Bool) : Prop :=
  ∃ ρ, o = some (a, ρ) ∧ Cm.com k a ρ = c

/-- The binding reduction: run the committer on key `k`, then rewind it on both receiver
bits `b = 0, 1`; it breaks binding iff the two openings are valid openings of the same
commitment to different bits. -/
def bindBreak (Cm : Commit) (A : Committer Cm) (w : A.Ω × Cm.K) : Prop :=
  ValidOpen Cm w.2 (A.c w.1 w.2) (A.reveal w.1 w.2 false) false ∧
    ValidOpen Cm w.2 (A.c w.1 w.2) (A.reveal w.1 w.2 true) true ∨
  ValidOpen Cm w.2 (A.c w.1 w.2) (A.reveal w.1 w.2 false) true ∧
    ValidOpen Cm w.2 (A.c w.1 w.2) (A.reveal w.1 w.2 true) false

/-- Binding advantage of the rewinding reduction (honest uniform key). -/
noncomputable def advBind (Cm : Commit) (A : Committer Cm) : ℝ :=
  prob (bindBreak Cm A)

/-! ## Naor's commitment -/

/-- Naor's commitment from `G : S → V`: key `k : V`, coins `s : S`, commitment to `b` is
`G s` if `b = 0` and `G s + k` if `b = 1`. -/
def naor {S V : Type} [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] [AddCommGroup V]
    (G : S → V) : Commit where
  K := V
  ρ := S
  C := V
  com k b s := if b then G s + k else G s

/-- The two hiding reductions for Naor's commitment: given `y`, run the receiver `A` to get
its key `k` and output its guess on `y` (`naorRed G A false`) or on `y + k`
(`naorRed G A true`). -/
def naorRed {S V : Type} [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] [AddCommGroup V]
    (G : S → V) (A : Receiver (naor G)) (b : Bool) : Dist V where
  C := A.Ω
  run ω y := A.guess ω (if b then y + (show V from A.key ω) else y)

/-! ## Blum's coin flip

The receiver `B` sends a key `k`, the committer sends `c = com k a ρ` for a uniform bit `a`,
`B` sends a bit `b`, and the committer opens. The output is `a ⊕ b`. -/

/-- Output of Blum's protocol with an honest committer (coins `(a, ρ)`) and a receiver that
picks its key with `A.key` and its bit with `A.guess` (a receiver that aborts can be
modelled as sending a fixed bit, since the honest committer then outputs `a ⊕ 0`). -/
def blumOutHonestCommitter (Cm : Commit) (A : Receiver Cm) (w : A.Ω × Bool × Cm.ρ) : Bool :=
  xor w.2.1 (A.guess w.1 (Cm.com (A.key w.1) w.2.1 w.2.2))

/-- Against a malicious committer `A` and the honest receiver (uniform key `k` and bit `b`):
the event that `A` produces a valid opening to some `a` with `a ⊕ b = β`. -/
def blumWinsCommitter (Cm : Commit) (A : Committer Cm) (β : Bool) (w : A.Ω × Cm.K × Bool) :
    Prop :=
  ∃ a, ValidOpen Cm w.2.1 (A.c w.1 w.2.1) (A.reveal w.1 w.2.1 w.2.2) a ∧ xor a w.2.2 = β

/-! ## Two-party coin-flipping protocols and fail-stop adversaries -/

/-- A two-party coin-flipping protocol in which messages alternate, `A` sending first.
Message `i` (`0`-based) is sent by `A` if `i` is even and by `B` if `i` is odd, computed from
the sender's coins and the transcript so far. `outA`/`outB` give each party's output bit as a
function of its coins and the transcript received so far: a party whose partner aborts
outputs this value on the current transcript, and at the end of an `r`-message protocol each
party outputs it on the full transcript. -/
structure Protocol where
  RA : Type
  [fintypeRA : Fintype RA]
  [nonemptyRA : Nonempty RA]
  RB : Type
  [fintypeRB : Fintype RB]
  [nonemptyRB : Nonempty RB]
  M : Type
  msgA : RA → List M → M
  msgB : RB → List M → M
  outA : RA → List M → Bool
  outB : RB → List M → Bool

attribute [instance] Protocol.fintypeRA Protocol.nonemptyRA Protocol.fintypeRB
  Protocol.nonemptyRB

namespace Protocol

variable (P : Protocol)

/-- The honest transcript of the first `k` messages. -/
def trans (P : Protocol) (a : P.RA) (b : P.RB) : ℕ → List P.M
  | 0 => []
  | k + 1 => trans P a b k ++ [if k % 2 = 0 then P.msgA a (trans P a b k)
                               else P.msgB b (trans P a b k)]

/-- In an honest `r`-message execution both parties output the same bit. -/
def Agree (r : ℕ) : Prop :=
  ∀ a b, P.outA a (P.trans a b r) = P.outB b (P.trans a b r)

/-- Output of honest `B` when `A` is fail-stop: `A` follows the protocol but, before each of
its messages (transcript length `k < r`, `k` even), aborts iff `ab a (transcript)`. If `A`
aborts at length `k`, `B` outputs `outB` on the length-`k` transcript; otherwise `B`
outputs `outB` on the full transcript. -/
def runA (r : ℕ) (ab : P.RA → List P.M → Bool) (a : P.RA) (b : P.RB) : Bool :=
  match (List.range r).find? (fun k => k % 2 == 0 && ab a (P.trans a b k)) with
  | some k => P.outB b (P.trans a b k)
  | none => P.outB b (P.trans a b r)

/-- Output of honest `A` when `B` is fail-stop (aborts before its message at odd length
`k < r` iff `ab b (transcript)`). -/
def runB (r : ℕ) (ab : P.RB → List P.M → Bool) (a : P.RA) (b : P.RB) : Bool :=
  match (List.range r).find? (fun k => k % 2 == 1 && ab b (P.trans a b k)) with
  | some k => P.outA a (P.trans a b k)
  | none => P.outA a (P.trans a b r)

/-- Bias of the honest party's output when `A` is fail-stop with abort rule `ab`. -/
noncomputable def biasA (r : ℕ) (ab : P.RA → List P.M → Bool) : ℝ :=
  |prob (fun w : P.RA × P.RB => P.runA r ab w.1 w.2 = true) - 1 / 2|

/-- Bias of the honest party's output when `B` is fail-stop with abort rule `ab`. -/
noncomputable def biasB (r : ℕ) (ab : P.RB → List P.M → Bool) : ℝ :=
  |prob (fun w : P.RA × P.RB => P.runB r ab w.1 w.2 = true) - 1 / 2|

/-! ### Cleve's explicit fail-stop attacks

For the sender of message `i`:
* `attV i β`: at transcript length `i`, compute your own output after sending message `i`;
  abort (before sending it) iff that output is not `β`.
* `attW i β`: at transcript length `i + 2`, abort iff your own output after message `i`
  (computed on the first `i + 1` messages) was `β`. -/

/-- `attV` for `A`. -/
def attVA (i : ℕ) (β : Bool) : P.RA → List P.M → Bool :=
  fun a t => t.length == i && P.outA a (t ++ [P.msgA a t]) != β

/-- `attV` for `B`. -/
def attVB (i : ℕ) (β : Bool) : P.RB → List P.M → Bool :=
  fun b t => t.length == i && P.outB b (t ++ [P.msgB b t]) != β

/-- `attW` for `A`. -/
def attWA (i : ℕ) (β : Bool) : P.RA → List P.M → Bool :=
  fun a t => t.length == i + 2 && P.outA a (t.take (i + 1)) == β

/-- `attW` for `B`. -/
def attWB (i : ℕ) (β : Bool) : P.RB → List P.M → Bool :=
  fun b t => t.length == i + 2 && P.outB b (t.take (i + 1)) == β

/-- `A` aborts immediately. -/
def attStart : P.RA → List P.M → Bool := fun _ _ => true

/-- Bias of `attV i β`, played by the sender of message `i`. -/
noncomputable def biasV (r i : ℕ) (β : Bool) : ℝ :=
  if i % 2 = 0 then P.biasA r (P.attVA i β) else P.biasB r (P.attVB i β)

/-- Bias of `attW i β`, played by the sender of message `i`. -/
noncomputable def biasW (r i : ℕ) (β : Bool) : ℝ :=
  if i % 2 = 0 then P.biasA r (P.attWA i β) else P.biasB r (P.attWB i β)

end Protocol

end CityCoin


