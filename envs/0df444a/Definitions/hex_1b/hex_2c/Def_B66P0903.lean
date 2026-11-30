-- Prove2me | Definitions.hex_1b.hex_2c.Def_B66P0903
-- name    : B66P0903
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:35:17.633702+00:00
-- url     : https://prove2.me/theorems/1b2c8b74-3c90-57ef-a149-1f1a148de532
-- title:
--   Single-output Boolean circuits with shared wires and ordered first-hit selectors
-- statement:
--   Fresh and existing signals may be reused freely. Constants and negation are uncharged; all two-input gates cost one. Labels after the last nondefault position can be ignored.
-- source:
--   Formalized research result, inventory entry P09-03.

import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Bounds.Defs

namespace FirstHitGateCount

/-- At any stage every previous wire can be reused. A gate adds a fresh wire `none`;
old wires remain available under `some`. Count binary gates only. -/
inductive Net : Type → Type 1 where
  | out {A : Type} (a : A) : Net A
  | lit {A : Type} (b : Bool) (next : Net (Option A)) : Net A
  | neg {A : Type} (a : A) (next : Net (Option A)) : Net A
  | bin {A : Type} (op : Bool → Bool → Bool) (a b : A) (next : Net (Option A)) : Net A

def value {A : Type} : Net A → (A → Bool) → Bool
  | .out a, v => v a
  | .lit bit t, v => value t (fun o => o.elim bit v)
  | .neg a t, v => value t (fun o => o.elim (!v a) v)
  | .bin op a b t, v => value t (fun o => o.elim (op (v a) (v b)) v)

def gates {A : Type} : Net A → Nat
  | .out _ => 0 | .lit _ t | .neg _ t => gates t | .bin _ _ _ t => gates t+1

/-- Earlier labels may be arbitrary. The last active label is opposite to the default.
Unselected trailing labels equal to the default do not enter the selector. -/
def select : (xs : List Bool) → Bool → (Fin (xs.length+1) → Bool) → Bool
  | [], d, v => if v 0 then !d else d
  | b::xs, d, v => if v 0 then b else select xs d (fun i => v i.succ)

end FirstHitGateCount


