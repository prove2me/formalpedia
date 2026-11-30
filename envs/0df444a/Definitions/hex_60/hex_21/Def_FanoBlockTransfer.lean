-- Prove2me | Definitions.hex_60.hex_21.Def_FanoBlockTransfer
-- name    : FanoBlockTransfer
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-29T11:29:06.931305+00:00
-- url     : https://prove2.me/theorems/6021be26-80bd-5cec-943b-40da9af6174a
-- title:
--   Ports, marked edges, and the candidate transfer table of the ordered Fano block
-- statement:
--   Definitions of the six ordered constraints, the three port types, both closing modes, and the explicit 64-mask table. The separate classification theorem identifies this table with existential feasibility.
-- source:
--   TradeCatLabs, P06, Ordered four-regular Fano chain, section 3 (complete local transfer classification), research revision ebb73b45440d942cd7b502b0edee1edd3120eb4b.

import Std

/-! A colour is a pair label and a sign. The involution keeps the label
and changes the sign. The distinguished colour is `(a, false)`. -/
namespace FanoBlock

abbrev Color (α : Type) := α × Bool

def flip {α : Type} (x : Color α) : Color α := (x.1, !x.2)

def port {α : Type} [DecidableEq α] (a : α) (x : Color α) : Nat :=
  if x.1 = a then (if x.2 then 1 else 0) else 2

def edge {α : Type} (marked : Bool) (x y z : Color α) : Prop :=
  if marked then flip z = x ∨ flip z = y else x ≠ y ∨ flip z = x

def admissible {α : Type} (m : BitVec 6) (u v w p q r s : Color α) : Prop :=
  edge (m.getLsbD 0) u p q ∧ edge (m.getLsbD 1) u r s ∧
  edge (m.getLsbD 2) v p r ∧ edge (m.getLsbD 3) v q s ∧
  edge (m.getLsbD 4) w p s ∧ edge (m.getLsbD 5) w q r

/-- Columns 0–2 select the output port type; 3 and 4 close the block
against the anchor with a free or marked edge, respectively. -/
def observed {α : Type} [DecidableEq α] (a : α) (i : Fin 3) (j : Fin 5)
    (u v w : Color α) : Prop :=
  port a u = i.val ∧ (if j.val < 3 then port a v = j.val
    else edge (decide (j.val = 4)) (a, false) v w)

def realizable {α : Type} [DecidableEq α] (a : α) (m : BitVec 6)
    (i : Fin 3) (j : Fin 5) : Prop :=
  ∃ u v w p q r s : Color α, admissible m u v w p q r s ∧ observed a i j u v w

/-- The three possible ordinary row-major relations have bit encodings
273 (identity), 501 (all except 0↔1), and 511 (full). -/
def table (m : BitVec 6) (i : Fin 3) (j : Fin 5) : Bool :=
  if j.val < 3 then
    if m = 63 then decide (i.val = j.val)
    else if [30,31,45,47,55,59,61,62].contains m then
      !(decide (i.val + j.val = 1))
    else true
  else if j.val = 3 then !(m == 63 && i.val == 0)
  else if m == 59 || m == 63 then i.val == 1
  else if [31,47,55,61,62].contains m then i.val != 0
  else true

end FanoBlock


