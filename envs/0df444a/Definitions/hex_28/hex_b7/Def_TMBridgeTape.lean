-- Prove2me | Definitions.hex_28.hex_b7.Def_TMBridgeTape
-- name    : TMBridgeTape
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T04:58:35.839417+00:00
-- url     : https://prove2.me/theorems/28b74f5f-3567-5fdd-a83b-e68c2867ec00
-- title:
--   Encoding stability under one OAI tape write
-- statement:
--   If $T$ is an OAI tape and $(a,M)$ is a write/move operation, then the absolute content of $T.\mathrm{apply}(a,M)$ differs from that of $T$ only at the old head address $T.\mathrm{pos}$, where it equals $a$. Combined with the layout encoding, this says that only the cell covering the old head position changes its encoded symbol, while all other cells of the corresponding R or L strip retain their encoded values. Formalization Note: the principal lemma is `tape_apply_absolute`, together with `encAt_apply_active` and `encAt_apply_ne`.

import Mathlib
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_32.hex_d7.Def_BridgeLayout
namespace OAI.Computability.IntegerMultiplication
open TM
open Bridge
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Applying an operation only changes the absolute content at the old head address. -/
lemma tape_apply_absolute {A : Type} (T : Tape A) (op : A × Move) (i : ℤ) :
    (T.apply op).absolute i = if i = T.pos then op.1 else T.absolute i := by
  unfold Tape.apply Tape.absolute
  by_cases hpos : i = T.pos
  · subst i
    simp [sub_eq_add_neg]
  · simp only [if_neg hpos]
    by_cases hz : i - (T.pos + op.2.shift) + op.2.shift = 0
    · have : i = T.pos := by
        generalize hs : op.2.shift = s at hz
        linarith
      exact (hpos this).elim
    · ring_nf at hz ⊢
      simp [hz]

/-- The new head address after applying a move. -/
lemma tape_apply_pos {A : Type} (T : Tape A) (op : A × Move) :
    (T.apply op).pos = T.pos + op.2.shift := by rfl

/-- The scanned symbol before the move. -/
lemma tape_view_zero_absolute {A : Type} (T : Tape A) : T.view 0 = T.absolute T.pos := by
  unfold Tape.absolute
  simp

namespace Bridge

/-- If a bridge cell encodes an address reached by an OAI write, the side and the cell index
are forced (for cells `p ≥ 1`, where the encoding is injective). -/
lemma encAddr_eq_pos_side {A : Type} (T : Tape A) (p : ℕ) (hp : 1 ≤ p) (sd : Bool)
    (h : encAddr p sd = T.pos) : sd = headSide T ∧ p = headCell T := by
  by_cases hz : T.pos < 0
  · have hhead : headSide T = true := by simp [headSide, hz]
    have hsd : sd = true := by
      cases sd <;> simp [encAddr, hz] at h ⊢
      omega
    subst sd
    rw [hhead]
    exact ⟨rfl, (encAddr_eq_pos_iff T p hp).mp (by simpa [hhead] using h)⟩
  · have hhead : headSide T = false := by simp [headSide, hz]
    have hsd : sd = false := by
      cases sd <;> simp [encAddr, hz] at h ⊢
      omega
    subst sd
    rw [hhead]
    exact ⟨rfl, (encAddr_eq_pos_iff T p hp).mp (by simpa [hhead] using h)⟩

/-- The active bridge cell after the write holds exactly the written symbol. -/
lemma encAt_apply_active {A : Type} (T : Tape A) (a : A) (mv : TM.Move) :
    encAt (T.apply (a, mv)) (headCell T) (headSide T) = some (a, decide (headCell T = 1)) := by
  unfold encAt
  rw [tape_apply_absolute, if_pos (encAddr_headCell T)]

/-- Every other cell (on either side, with `p ≥ 1`) is unchanged by the OAI write. -/
lemma encAt_apply_ne {A : Type} (T : Tape A) (a : A) (mv : TM.Move)
    (p : ℕ) (hp : 1 ≤ p) (sd : Bool)
    (hne : sd ≠ headSide T ∨ p ≠ headCell T) :
    encAt (T.apply (a, mv)) p sd = encAt T p sd := by
  have haddr : encAddr p sd ≠ T.pos := by
    intro heq
    rcases encAddr_eq_pos_side T p hp sd heq with ⟨hsdeq, hpeq⟩
    rcases hne with hsdne | hpne
    · exact hsdne hsdeq
    · exact hpne hpeq
  unfold encAt
  rw [tape_apply_absolute, if_neg haddr]

end Bridge
end OAI.Computability.IntegerMultiplication


