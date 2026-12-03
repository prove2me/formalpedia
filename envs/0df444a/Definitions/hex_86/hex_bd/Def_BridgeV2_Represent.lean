-- Prove2me | Definitions.hex_86.hex_bd.Def_BridgeV2_Represent
-- name    : BridgeV2_Represent
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T07:34:09.769919+00:00
-- url     : https://prove2.me/theorems/86bdcf03-b91f-5e45-9acc-bb5435f09756
-- title:
--   Representation invariant for the corrected bridge
-- statement:
--   `Represent` is the invariant of the simulation phase: the bridge state is $\mathsf{inl}(q,s)$, each strip cell $p\ge 1$ encodes the absolute content of its logical OAI tape, the active strip head sits at the encoded head cell, and the inactive strip head is parked at the boundary cell $1$. The side-switch rule read from the boundary flag is proved to agree with the head side of the OAI tape after a move. Formalization Note: the key result is `bridgeSide_eq_headSide`, obtained from `headStep_matches` of the layout module.

import Mathlib
import Definitions.hex_db.hex_c2.Def_BridgeV2_TMRule
import Definitions.hex_32.hex_d7.Def_BridgeLayout
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_28.hex_b7.Def_TMBridgeTape

namespace OAI.Computability.IntegerMultiplication.BridgeV2
open IntMul
open OAI.Computability.IntegerMultiplication.TM
open OAI.Computability.IntegerMultiplication.Bridge
set_option autoImplicit false
set_option maxHeartbeats 0

variable {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]

variable (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
variable (m : TM.Rule A Q I)
variable (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
variable (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank)

/-- Represent: during the simulation phase the bridge configuration faithfully encodes
the OAI configuration. The *active* strip's head is at `headCell T`; the inactive strip's
head is parked at cell 1 (the boundary cell). Both conventions are maintained by `mkBridge`.
Cells are only faithful from index 1 on; cell 0 is never visited in the simulation phase. -/
def Represent (c : Config A Q I) (side : I → Bool)
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg) : Prop :=
  d.state = Sum.inl (c.pc, side) ∧
  (∀ i : I, ∀ p : ℕ, 1 ≤ p → d.cells (L.idxR i) p = encAt (c.tape i) p false) ∧
  (∀ i : I, ∀ p : ℕ, 1 ≤ p → d.cells (L.idxL i) p = encAt (c.tape i) p true) ∧
  (∀ i : I, side i = headSide (c.tape i) ∧
    (if side i then
       d.head (L.idxL i) = headCell (c.tape i) ∧ d.head (L.idxR i) = 1
     else
       d.head (L.idxR i) = headCell (c.tape i) ∧ d.head (L.idxL i) = 1))

/-- The physical tape holding the active side of logical tape `i`. -/
def activeIdx (side : I → Bool) (i : I) :
    Fin (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).k :=
  if side i then L.idxL i else L.idxR i

/-- The boundary flag read from the active bridge cell. -/
def activeFlag
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (side : I → Bool) (i : I) : Bool :=
  bflag (d.cells (activeIdx L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank side i)
    (d.head (activeIdx L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank side i)))

/-- The side-switching rule used by `mkBridge`, factored through the boundary flag. -/
def bridgeSideFlag (side : I → Bool) (flag : I → Bool)
    (ops : I → A × TM.Move) (i : I) : Bool :=
  let sd := side i
  let f := flag i
  match (ops i).2 with
  | .left => if !sd && f then true else sd
  | .right => if sd && f then false else sd
  | .stay => sd

/-- Boolean form of the side-switch rule, as written in `mkBridge`. -/
def bridgeSideBool (side : I → Bool) (flag : I → Bool)
    (ops : I → A × TM.Move) (i : I) : Bool :=
  match (ops i).2 with
  | .left => !side i && flag i || side i
  | .right => (!side i || !flag i) && side i
  | .stay => side i

lemma bridgeSideBool_eq_flag (side : I → Bool) (flag : I → Bool)
    (ops : I → A × TM.Move) :
    bridgeSideBool side flag ops = bridgeSideFlag side flag ops := by
  funext i
  unfold bridgeSideBool bridgeSideFlag
  dsimp
  cases side i <;> cases flag i <;> cases (ops i).2 <;> simp

/-- The side-switching rule used by `mkBridge` in the simulation state. -/
def bridgeSide
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (side : I → Bool) (ops : I → A × TM.Move) (i : I) : Bool :=
  bridgeSideFlag side (activeFlag L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank d side) ops i

/-- `bridgeSide` coincides with the OAI head side after the move. -/
lemma bridgeSide_eq_headSide (c : Config A Q I) (side : I → Bool)
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (ops : I → A × TM.Move)
    (hRep : Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c side d)
    (i : I) :
    bridgeSide L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank d side ops i =
      headSide ((c.tape i).apply (ops i)) := by
  rcases hRep with ⟨_, hR, hL, hsides⟩
  have hsdi : side i = headSide (c.tape i) := (hsides i).1
  have hheads := (hsides i).2
  rw [hsdi] at hheads
  unfold bridgeSide bridgeSideFlag
  dsimp
  rw [hsdi]
  have hflag :
      activeFlag L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank d side i =
        decide (headCell (c.tape i) = 1) := by
    unfold activeFlag activeIdx
    rw [hsdi]
    cases hpos : headSide (c.tape i)
    · simp [hpos] at hheads ⊢
      rw [hheads.1, hR i (headCell (c.tape i)) (one_le_headCell (c.tape i)), bflag_encAt]
    · simp [hpos] at hheads ⊢
      rw [hheads.1, hL i (headCell (c.tape i)) (one_le_headCell (c.tape i)), bflag_encAt]
  rw [hflag]
  have hb := bridgeSide_of_flag (headSide (c.tape i)) (headCell (c.tape i)) (ops i).2
  exact hb.trans (congrArg Prod.fst (headStep_matches (c.tape i) (ops i).1 (ops i).2))

end OAI.Computability.IntegerMultiplication.BridgeV2


