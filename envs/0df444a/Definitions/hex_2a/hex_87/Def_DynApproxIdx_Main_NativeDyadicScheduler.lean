-- Prove2me | Definitions.hex_2a.hex_87.Def_DynApproxIdx_Main_NativeDyadicScheduler
-- name    : DynApproxIdx_Main_NativeDyadicScheduler
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T00:31:47.424782+00:00
-- url     : https://prove2.me/theorems/2a872470-96df-584a-a804-1e4c6a788cb1
-- title:
--   Native dyadic slot, checkpoint, point replay and reclamation contracts
-- statement:
--   A stable ring slot represents a suspended range-tree build, point ordinal lists, a pending record deletion queue, and a packed allocation log. Host fragment postconditions quantify over actual DynBrooks runs and the existing range-tree representation, preserving other slots and host streams.
-- source:
--   Charalampopoulos, Ellert, and Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, Sections 7.1–7.2 and Fact 8.3. These are proposed native refinements of the delayed dyadic schedule and deletion-only geometric backend. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_2a.hex_ca.Def_DynApproxIdx_Main_DynamicPairedErrataReduction
import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram

namespace DynApproxIdx.Main.NativeDyadicScheduler

open DynBrooks
open DelayedDyadicCover
open ErrataRebuild (Action State target)
open PairedStaticRectangles (Point pointIDs livePoints)

set_option autoImplicit false

/-- The ring is larger than the live window of six consecutive ordinals.
Retired slots can still hold a bounded reclamation job. -/
def slot (b : Block) : ℕ := Nat.pair b.1 (b.2 % 8)

def addr (slotKey field index : ℕ) : ℕ :=
  128 + Nat.pair slotKey (Nat.pair field index)

/-- Each field occupies a separate address family within a slot. -/
def word {w : ℕ} (s : Config w) (slotKey field index : ℕ) : ℕ :=
  (s.mem (addr slotKey field index)).toNat

def owner {w : ℕ} (s : Config w) (b : Block) : Prop :=
  word s (slot b) 0 0 = b.2 + 1

def wordsAt {w : ℕ} (s : Config w) (slotKey field start : ℕ) (xs : List ℕ) : Prop :=
  ∀ i x, xs[i]? = some x → word s slotKey field (start+i) = x

def data {w : ℕ} (s : Config w) (slotKey index : ℕ) : BitVec w :=
  s.mem (addr slotKey 1 index)

def snapshot {w : ℕ} (s : Config w) (b : Block) (input : List ℕ) : Config w :=
  ⟨word s (slot b) 0 1, data s (slot b),
    input.drop (word s (slot b) 0 2), 0, [], ∅⟩

/-- A fixed private input array stays resident while the builder consumes
words. The physical host input stream is inaccessible to the builder. -/
def checkpoint {w : ℕ} (s : Config w) (b : Block) (input : List ℕ)
    (virtual : Config w) : Prop :=
  owner s b ∧ wordsAt s (slot b) 2 0 input ∧
  word s (slot b) 0 3 = input.length ∧
  word s (slot b) 0 2 = input.length - virtual.input.length ∧
  (snapshot s b input).input = virtual.input ∧
  (snapshot s b input).pc = virtual.pc ∧ (snapshot s b input).mem = virtual.mem

def wholeBuild {w : ℕ} (pts : List Point) (steps : ℕ) : Config w :=
  DynBrooks.run RangeTree.RAM.buildProgram (fun _ => 0) (initConfig w (pointWords pts)) steps

def accessed {w : ℕ} (s : Config w) : Instr → List ℕ
  | .one i | .read i | .write i | .coin i | .bltz i _ => [i]
  | .add i j k | .sub i j k | .mul i j k | .udiv i j k | .umod i j k
  | .band i j k | .bor i j k | .bxor i j k | .shl i j k | .shr i j k => [i,j,k]
  | .load i j => [i,j,(s.mem j).toNat]
  | .store i j => [i,j,(s.mem i).toNat]
  | .jmp _ | .halt => []

def AccessFits {w : ℕ} (P : Program) (virtualLimit : ℕ) (s : Config w) : Prop :=
  ∀ op, P[s.pc]? = some op → ∀ a ∈ accessed s op, a < virtualLimit

def BuildFits {w : ℕ} (virtualLimit : ℕ) (pts : List Point) (steps : ℕ) : Prop :=
  ∀ t ≤ steps, let s := wholeBuild (w := w) pts t
    AccessFits RangeTree.RAM.buildProgram virtualLimit s ∧
    ∀ i ≥ virtualLimit, s.mem i = 0

/-- Include both the persistent length register and the range-tree arrays. -/
def rangeState {w : ℕ} (s : Config w) (b : Block) (pts : List Point) (S : Set ℕ) : Prop :=
  RangeTree.Represents
    ({ s with mem := data s (slot b), input := [], output := [] }) pts S

/-- Per-record point ordinal lists use a length word and a packed array of
ordinals. Range-tree coordinates and the scheduler queue occupy other fields. -/
def pointList {w : ℕ} (s : Config w) (b : Block) (pts : List Point) (id : ℕ) : Prop :=
  word s (slot b) 3 id = (pointIDs pts id).length ∧
  ∀ i p, (pointIDs pts id)[i]? = some p →
    word s (slot b) 4 (Nat.pair id i) = p

def queued {w : ℕ} (s : Config w) (b : Block) (head : ℕ) (pending : List ℕ) : Prop :=
  word s (slot b) 0 4 = head ∧
  word s (slot b) 0 5 = head + pending.length ∧
  wordsAt s (slot b) 5 head pending

/-- Tag zero is one replay tick, tag one is an ordinary record deletion.
The argument word is ignored on a tick. -/
def editCode (a : Action) : ℕ × ℕ :=
  match a with
  | .insertionTick => (0,0)
  | .erase id => (1,id)
  | .idle => (2,0)

/-- Register values used to enter an emitted host fragment. -/
def args {w : ℕ} (s : Config w) (xs : List ℕ) : Prop :=
  ∀ i x, xs[i]? = some x → (s.mem i).toNat = x

def inputFits (w : ℕ) (xs : List ℕ) : Prop := ∀ x ∈ xs, x < 2^w

def addressFits (w k addressBound : ℕ) : Prop :=
  ∀ field ≤ 8, ∀ i < addressBound, addr k field i < 2^w

def inSlot (k a : ℕ) : Prop := ∃ field ≤ 7, ∃ i, a = addr k field i

def Frame {w : ℕ} (k : ℕ) (s z : Config w) : Prop :=
  z.input = s.input ∧ z.output = s.output ∧ z.coinPos = s.coinPos ∧
  ∀ a ≥ 128, ¬ inSlot k a → z.mem a = s.mem a

/-- Host run with a time bound and a physical frame at every prefix. -/
def FragmentRunWith {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (exit k budget : ℕ) (post : ℕ → Config w → Prop) : Prop :=
  ∃ cost ≤ budget,
    let z := DynBrooks.run P ω s cost
    z.pc = exit ∧ post cost z ∧
    (∀ t < cost, ¬IsCompleted P (DynBrooks.run P ω s t)) ∧
    ∀ t ≤ cost, Frame k s (DynBrooks.run P ω s t) ∧
      usedCells (DynBrooks.run P ω s t) ≤ usedCells s + t

def FragmentRun {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (exit k budget : ℕ) (post : Config w → Prop) : Prop :=
  FragmentRunWith P ω s exit k budget (fun _ => post)

/-- Physical checkpoints expose every successive live point set in the
deletion log, including the original range-tree state. -/
def PointTrace {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (b : Block) (pts : List Point) (S : Set ℕ) (ops : List RROp) (cost : ℕ) : Prop :=
  ∃ cuts : ℕ → ℕ, cuts 0 = 0 ∧
    (∀ j < ops.length, cuts j < cuts (j+1)) ∧
    ∀ j ≤ ops.length, cuts j ≤ cost ∧
      rangeState (DynBrooks.run P ω s (cuts j)) b pts
        ((ops.take j).foldl (fun U op => op.apply U) S)

/-- The isolated virtual range deletion kernel. A host fragment must
marshal the one private word and resume the concrete emitted erase code. -/
def EraseKernel (w fuel virtualLimit : ℕ) (pts : List Point) : Prop :=
  ∀ (s : Config w) (S : Set ℕ) (id : ℕ), S ⊆ {j | j < pts.length} → id ∈ S →
    RangeTree.Represents s pts S →
    (∀ i ≥ virtualLimit, s.mem i = 0) →
    let initial := { s with pc := 0, input := [id], output := [], coinPos := 0 }
    ∃ cost ≤ fuel,
      let z := DynBrooks.run RangeTree.RAM.eraseProgram (fun _ => 0) initial cost
      z.pc = RangeTree.RAM.eraseProgram.length ∧ z.input = [] ∧
      RangeTree.Represents z pts ((RROp.del id).apply S) ∧
      ∀ t ≤ cost,
        let v := DynBrooks.run RangeTree.RAM.eraseProgram (fun _ => 0) initial t
        AccessFits RangeTree.RAM.eraseProgram virtualLimit v ∧
        ∀ i ≥ virtualLimit, v.mem i = 0

/-- The allocation log supports constant-time membership tests. Indices
are logged when first touched, even if their value subsequently becomes zero. -/
def payloadLog {w : ℕ} (s : Config w) (b : Block) (locations : List (ℕ × ℕ)) : Prop :=
  word s (slot b) 0 7 = locations.length ∧ locations.Nodup ∧
  (∀ j f i, locations[j]? = some (f,i) → 1 ≤ f ∧ f ≤ 5 ∧
    word s (slot b) 6 (2*j) = f ∧ word s (slot b) 6 (2*j+1) = i ∧
    word s (slot b) 7 (Nat.pair f i) = j+1) ∧
  (∀ f i, 1 ≤ f → f ≤ 5 → s.mem (addr (slot b) f i) ≠ 0 → (f,i) ∈ locations) ∧
  (∀ i ≥ 2*locations.length, s.mem (addr (slot b) 6 i) = 0) ∧
  ∀ n, s.mem (addr (slot b) 7 n) ≠ 0 → ∃ f i, (f,i) ∈ locations ∧ Nat.pair f i = n

/-- A reclamation descriptor enumerates all occupied payload words. Field
6 stores pairs of payload field and index in two consecutive words.
Field 0 words 6 and 7 store the sweep cursor and total length. -/
def sweepState {w : ℕ} (s : Config w) (b : Block) (done : ℕ)
    (locations : List (ℕ × ℕ)) : Prop :=
  owner s b ∧ word s (slot b) 0 6 = done ∧ word s (slot b) 0 7 = locations.length ∧
  done ≤ locations.length ∧ locations.Nodup ∧
  (∀ j f i, locations[j]? = some (f,i) → 1 ≤ f ∧ f ≤ 5 ∧
    if j < done then s.mem (addr (slot b) f i) = 0 ∧
      s.mem (addr (slot b) 6 (2*j)) = 0 ∧ s.mem (addr (slot b) 6 (2*j+1)) = 0 ∧
      s.mem (addr (slot b) 7 (Nat.pair f i)) = 0
    else word s (slot b) 6 (2*j) = f ∧ word s (slot b) 6 (2*j+1) = i ∧
      word s (slot b) 7 (Nat.pair f i) = j+1) ∧
  (∀ f i, 1 ≤ f → f ≤ 5 → s.mem (addr (slot b) f i) ≠ 0 → (f,i) ∈ locations) ∧
  (∀ i ≥ 2*locations.length, s.mem (addr (slot b) 6 i) = 0) ∧
  ∀ n, s.mem (addr (slot b) 7 n) ≠ 0 → ∃ f i, (f,i) ∈ locations ∧ Nat.pair f i = n

def free {w : ℕ} (s : Config w) (b : Block) : Prop :=
  ∀ f ≤ 7, ∀ i, s.mem (addr (slot b) f i) = 0

def sweepHeader {w : ℕ} (s : Config w) (b : Block) : Prop :=
  ∀ i ≥ 8, s.mem (addr (slot b) 0 i) = 0

/-- The immediate singleton path stores one immutable identifier, its
liveness bit, and the physical owner. It uses no static builder. -/
def singleton {w : ℕ} (s : Config w) (ord id : ℕ) (live : Bool) : Prop :=
  owner s (0,ord) ∧ word s (slot (0,ord)) 0 8 = id ∧
  word s (slot (0,ord)) 0 9 = (if live then 1 else 0)

end DynApproxIdx.Main.NativeDyadicScheduler


