-- Prove2me | Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T03:53:44.334481+00:00
-- url     : https://prove2.me/theorems/fde19d29-a00d-5b90-a21c-12218ee8a5e3
-- title:
--   Arithmetic checker interface: IndexedGraph
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.IndexedGraph. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/IndexedGraph.lean; Git blob 90f8a5d0338b7e581f3817948f4a2812918e8eea; source SHA-256 8ce33102f9695a688cd6963ee2d4dee0ee58a4e4dbe6203bc77e008d6705e2ad; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Init.Data.Array.Lemmas

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
open HlawkaSchatten.BelowExponent.Vertex

open HlawkaSchatten.AboveExponent.Checks

open RationalInterval VaryingPowerTrace ArithmeticGraph

def indexedReadOne {α β : Type} (data : Array α) (i : ℕ) (f : α → β) : Option β :=
  (data[i]?).map f

def indexedReadTwo {α β : Type} (data : Array α) (i j : ℕ) (f : α → α → β) : Option β := do
  let a ← data[i]?
  let b ← data[j]?
  pure (f a b)

def indexedPrimitiveBounds (inputs prior : Array RatBounds) (op : Operation)
    (candidate : RatBounds) : Option RatBounds :=
  match op with
  | .input i => inputs[i]?
  | .rational q => some (RatBounds.point q)
  | .endpoint i upper =>
      indexedReadOne prior i (fun I => RatBounds.point (if upper then I.hi else I.lo))
  | .copy i => prior[i]?
  | .add i j => indexedReadTwo prior i j RatBounds.add
  | .sub i j => indexedReadTwo prior i j RatBounds.sub
  | .mul i j => indexedReadTwo prior i j RatBounds.mul
  | .divide i j => do
      let I ← prior[i]?
      let J ← prior[j]?
      if 0 < J.lo then some (positiveDivide I J) else none
  | .negate i => indexedReadOne prior i negate
  | .square i => indexedReadOne prior i (fun I => natImage I 2)
  | .natPower i m =>
      if m ≤ 16 then indexedReadOne prior i (fun I => natImage I m) else none
  | .rootHalf i => do
      let I ← prior[i]?
      if RationalPower.rootFence I 1 2 candidate.lo candidate.hi then some candidate else none
  | .realPower i j P N => do
      let I ← prior[i]?
      let Q ← prior[j]?
      if signedPowerCheck I Q P N then some (signedPowerOutput I Q P N) else none
  | .maximum i j => indexedReadTwo prior i j maximumBounds
  | .minimum i j => indexedReadTwo prior i j minimumBounds

def indexedNodeCheck (inputs prior : Array RatBounds) (node : Node) : Bool :=
  referencesCheck inputs.size prior.size node.operation &&
    (match indexedPrimitiveBounds inputs prior node.operation node.bounds with
    | none => false
    | some raw => enclosureCheck raw node.bounds)

def indexedCheckFrom (inputs prior : Array RatBounds) : List Node → Bool
  | [] => true
  | node :: ns =>
      indexedNodeCheck inputs prior node && indexedCheckFrom inputs (prior.push node.bounds) ns

def indexedCheckGuard (bounds : Array RatBounds) (g : NamedGuard) : Bool :=
  match bounds[g.node]? with
  | none => false
  | some I => validCheck I && decide (if guardStrict g.label then 0 < I.lo else 0 ≤ I.lo)

def indexedGraphCheck (inputs : Array RatBounds) (nodes : List Node)
    (guards : List NamedGuard) : Bool :=
  (inputs.all validCheck && indexedCheckFrom inputs #[] nodes) &&
    guards.all (indexedCheckGuard (nodes.toArray.map Node.bounds))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed


