-- Prove2me | Definitions.hex_8d.hex_87.Def_ExpansionBudgetDAG
-- name    : ExpansionBudgetDAG
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-29T12:24:02.569722+00:00
-- url     : https://prove2.me/theorems/8d87a8ab-6da1-53bc-b384-7cfd663adcba
-- title:
--   Ordered expansion DAG with bounded size dynamic program
-- statement:
--   Nodes have ordered backward references and local symbol counts. Reference zero denotes the most recently processed node. One evaluation materializes a list of unit symbols per expanded node; the other stores only capped counts. Both output the newest node first.
-- source:
--   TradeCatLabs, P07, budget test for direct expansion without materializing the expanded proof, research revision d537951f10171dc0390d68317485d3b2b7b284ad, 2026-11-29.

import Std

/-! A definition node contributes local symbols and one reference occurrence
for every entry in `refs`; duplicates are intentional and count repeatedly. -/
namespace ExpansionBudgetDAG

structure Node where
  localCost : Nat
  refs : List Nat
  deriving DecidableEq, Repr

/-- Reference 0 is the immediately preceding node, 1 the node before it, etc.
A well-formed topological presentation has no dangling backward distances. -/
def Ordered (nodes : List Node) : Prop :=
  ∀ (i : Nat) (node : Node), nodes[i]? = some node → ∀ r ∈ node.refs, r < i

/-- Lookup in the newest-first table. A missing entry denotes an empty expansion. -/
def prior {α : Type} (empty : α) : List α → Nat → α
  | [], _ => empty
  | a :: _, 0 => a
  | _ :: xs, r+1 => prior empty xs r

def expandNode (table : List (List Unit)) (node : Node) : List Unit :=
  node.refs.foldr (fun r rest => prior [] table r ++ rest) (List.replicate node.localCost ())

def countNode (budget : Nat) (table : List Nat) (node : Node) : Nat :=
  node.refs.foldr (fun r rest => min (budget+1) (prior 0 table r + rest))
    (min (budget+1) node.localCost)

def expansions (nodes : List Node) : List (List Unit) :=
  nodes.foldl (fun table node => expandNode table node :: table) []

def boundedSizes (budget : Nat) (nodes : List Node) : List Nat :=
  nodes.foldl (fun table node => countNode budget table node :: table) []

end ExpansionBudgetDAG


