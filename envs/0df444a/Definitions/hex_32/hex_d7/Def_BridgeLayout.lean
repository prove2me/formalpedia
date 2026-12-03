-- Prove2me | Definitions.hex_32.hex_d7.Def_BridgeLayout
-- name    : BridgeLayout
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T04:57:38.427317+00:00
-- url     : https://prove2.me/theorems/32d7ecff-d8ed-5a3a-85c7-67b9175903f0
-- title:
--   Two-strip layout and head encoding for OAI tapes
-- statement:
--   Let $I$ be a finite set of logical tapes. The layout assigns to each $i\in I$ a physical R strip at index $2+2e(i)$ and an L strip at $2+2e(i)+1$, reserving tapes $0,1$ for input and output, so the total number of strips is $k=2+2|I|$. Absolute OAI address $0$ is stored at cell $1$ with a boundary flag, address $n>0$ at cell $n+1$ of the R strip, and address $-n<0$ at cell $n$ of the L strip. The module proves that `headStep`, the $(side,cell)$ transition read off from this encoding, agrees exactly with the new head position of an OAI tape after applying a write and a move. Formalization Note: the leader lemmas are `encAddr_headCell`, `encAt_headCell`, `headStep_matches`, and `bridgeSide_of_flag`.

import Mathlib
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

namespace OAI.Computability.IntegerMultiplication

namespace Bridge

open OAI.Computability.IntegerMultiplication.TM
open IntMul

set_option autoImplicit false
set_option maxHeartbeats 0

abbrev BSym (A : Type) := Option (A × Bool)

def bcontent {A} (d : A) : BSym A → A
  | some (a, _) => a
  | none => d

def bflag {A} : BSym A → Bool
  | some (_, f) => f
  | none => false

/-- The bridge layout: physical tapes 0/1 are input/output; each logical tape i has
an R strip at index 2+2n and an L strip at 2+2n+1, where n = e i. -/
structure Layout (I : Type) [Fintype I] where
  e : I ≃ Fin (Fintype.card I)

namespace Layout

variable {I : Type} [Fintype I] (L : Layout I)

def k (L : Layout I) : ℕ := 2 + 2 * Fintype.card I

def idxR (i : I) : Fin L.k := ⟨2 + 2 * (L.e i).val, by dsimp [k]; omega⟩
def idxL (i : I) : Fin L.k := ⟨3 + 2 * (L.e i).val, by dsimp [k]; omega⟩

def inTape (L : Layout I) : Fin L.k := ⟨0, by dsimp [k]; omega⟩
def outTape (L : Layout I) : Fin L.k := ⟨1, by dsimp [k]; omega⟩

lemma idxR_ne_zero (i : I) : L.idxR i ≠ L.inTape := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [idxR, inTape] at hv
  omega

lemma idxL_ne_zero (i : I) : L.idxL i ≠ L.inTape := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [idxL, inTape] at hv
  omega

lemma idxR_ne_one (i : I) : L.idxR i ≠ L.outTape := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [idxR, outTape] at hv
  omega

lemma idxL_ne_one (i : I) : L.idxL i ≠ L.outTape := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [idxL, outTape] at hv
  omega

lemma inTape_ne_outTape : L.inTape ≠ L.outTape := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [inTape, outTape] at hv
  omega

lemma idxR_ne_idxL (i : I) : L.idxR i ≠ L.idxL i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [idxR, idxL] at hv
  omega

/-- Which logical tape/side a physical tape index belongs to. -/
def bandOf (j : Fin L.k) : Option (I × Bool) := by
  dsimp [k] at j
  by_cases hj : j.val < 2
  · exact none
  · by_cases he : j.val % 2 = 0
    · let n := (j.val - 2) / 2
      have hn : n < Fintype.card I := by omega
      exact some (L.e.symm ⟨n, hn⟩, false)
    · let n := (j.val - 3) / 2
      have hn : n < Fintype.card I := by omega
      exact some (L.e.symm ⟨n, hn⟩, true)

lemma bandOf_idxR (i : I) : L.bandOf (L.idxR i) = some (i, false) := by
  dsimp [bandOf, idxR]
  split_ifs with h1 h2
  · omega
  · rename_i hn
    congr 1
    simp [L.e.symm_apply_apply]
  · omega

lemma bandOf_idxL (i : I) : L.bandOf (L.idxL i) = some (i, true) := by
  dsimp [bandOf, idxL]
  split_ifs with h1 h2
  · omega
  · rename_i hn
    omega
  · congr 1
    simp [L.e.symm_apply_apply]

end Layout

end Bridge
end OAI.Computability.IntegerMultiplication

namespace OAI.Computability.IntegerMultiplication.Bridge

open IntMul
open OAI.Computability.IntegerMultiplication.TM

variable {A Q I : Type} [Fintype A] [Fintype Q] [Fintype I]

/-- The absolute OAI address stored at cell `p` of side `sd`. -/
def encAddr (p : ℕ) (sd : Bool) : ℤ := if sd then -(p : ℤ) else (p : ℤ) - 1

/-- Encode an OAI tape's absolute content at address `d : ℤ` into a bridge symbol.
The bridge stores address 0 at cell 1 (marked boundary) and address n>0 at cell n+1
on the R strip; address -n (n≥1) at cell n on the L strip. -/
def encAt {A} (T : Tape A) (p : ℕ) (sd : Bool) : BSym A :=
  some (T.absolute (encAddr p sd), p = 1)

/-- Position of an OAI tape head in the bridge: which side and which cell. -/
def headSide (T : Tape A) : Bool := T.pos < 0

def headCell (T : Tape A) : ℕ :=
  if T.pos < 0 then Int.toNat (-T.pos) else Int.toNat T.pos + 1

lemma one_le_headCell {A : Type} (T : Tape A) : 1 ≤ headCell T := by
  unfold headCell
  by_cases h : T.pos < 0
  · simp [h]
    have hne : (-T.pos).toNat ≠ 0 := by
      intro hz
      have hle : -T.pos ≤ 0 := Int.toNat_eq_zero.mp hz
      omega
    omega
  · simp [h]

lemma encAddr_headCell {A : Type} (T : Tape A) :
    encAddr (headCell T) (headSide T) = T.pos := by
  unfold encAddr headCell headSide
  by_cases h : T.pos < 0
  · simp [h]
    omega
  · simp [h]
    omega

lemma encAddr_eq_pos_iff {A : Type} (T : Tape A) (p : ℕ) (hp : 1 ≤ p) :
    encAddr p (headSide T) = T.pos ↔ p = headCell T := by
  constructor
  · intro h
    by_cases hz : T.pos < 0
    · unfold encAddr headSide at h
      simp [hz] at h
      unfold headCell
      simp [hz]
      omega
    · unfold encAddr headSide at h
      simp [hz] at h
      unfold headCell
      simp [hz]
      omega
  · intro h
    subst p
    exact encAddr_headCell T

lemma bflag_encAt {A : Type} (T : Tape A) (p : ℕ) (sd : Bool) :
    bflag (encAt T p sd) = decide (p = 1) := by rfl

lemma bcontent_encAt {A : Type} (d : A) (T : Tape A) (p : ℕ) (sd : Bool) :
    bcontent d (encAt T p sd) = T.absolute (encAddr p sd) := by rfl

/-- The bridge cell holding the OAI head stores exactly the scanned symbol. -/
lemma encAt_headCell {A : Type} (T : Tape A) :
    (bcontent (T.view 0) (encAt T (headCell T) (headSide T))) = T.view 0 := by
  unfold encAt
  simp only [bcontent]
  rw [encAddr_headCell]
  unfold Tape.absolute
  simp

/-- Bridge head transition on a logical tape, given current side/cell/move. -/
def headStep (sd : Bool) (cell : ℕ) (mv : TM.Move) : Bool × ℕ :=
  let boundary := cell = 1
  if sd then
    match mv with
    | .left => (true, cell + 1)
    | .right => if boundary then (false, 1) else (true, cell - 1)
    | .stay => (sd, cell)
  else
    match mv with
    | .left => if boundary then (true, 1) else (false, cell - 1)
    | .right => (false, cell + 1)
    | .stay => (sd, cell)

/-- Core agreement: headStep describes exactly the new head position after an OAI move. -/
lemma headStep_matches {A : Type} (T : Tape A) (a : A) (mv : TM.Move) :
    headStep (headSide T) (headCell T) mv =
      (headSide (T.apply (a, mv)), headCell (T.apply (a, mv))) := by
  unfold headSide headCell headStep Tape.apply
  simp only [TM.Move.shift]
  cases mv with
  | left =>
      by_cases hz : T.pos < 0
      · have hpos1 : T.pos < 1 := by omega
        simp [hz, hpos1]
        omega
      · by_cases h0 : T.pos = 0
        · rw [h0]
          norm_num
        · have hp : 0 < T.pos := by omega
          have hnlt : ¬ T.pos < 1 := by omega
          have hnle : ¬ T.pos ≤ 0 := by omega
          simp [hz, hnlt, hnle]
          omega
  | stay =>
      simp
  | right =>
      by_cases hz : T.pos < 0
      · by_cases hm1 : T.pos = -1
        · rw [hm1]
          norm_num
        · have hlt : T.pos + 1 < 0 := by omega
          have hne1 : (-T.pos).toNat ≠ 1 := by omega
          simp [hz, hlt, hne1]
          omega
      · have h0 : 0 ≤ T.pos := by omega
        have hlt : ¬ T.pos + 1 < 0 := by omega
        simp [hz, hlt]
        omega

/-- The side-switch rule used by the bridge machine coincides with `headStep` when the
boundary flag is read from the encoding. -/
lemma bridgeSide_of_flag (sd : Bool) (cell : ℕ) (mv : TM.Move) :
    (match mv with
     | .left => if !sd && decide (cell = 1) then true else sd
     | .right => if sd && decide (cell = 1) then false else sd
     | .stay => sd) = (headStep sd cell mv).1 := by
  cases sd <;> cases mv <;> simp [headStep] <;> split_ifs <;> simp_all

end OAI.Computability.IntegerMultiplication.Bridge


