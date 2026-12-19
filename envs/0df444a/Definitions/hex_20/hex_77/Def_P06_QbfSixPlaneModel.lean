-- Prove2me | Definitions.hex_20.hex_77.Def_P06_QbfSixPlaneModel
-- name    : P06_QbfSixPlaneModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:02:11.908461+00:00
-- url     : https://prove2.me/theorems/20778a46-8948-5713-ba3b-5899428882eb
-- title:
--   Topological numbering and six-plane encoding of normalized sparse QBF query tables
-- statement:
--   Defines a numbering of all normalized row sources in decreasing acyclic rank, a padded DAG with one-hot query and edge planes, a trace map, and the contract relating the normalized table, bit-stack language and finite quantified CNF predicate.
-- source:
--   Composes P06_SparseQbfBlockerResult, the row invariants of P06_EncodedQbfBlockerResult and P06_DagBitstackVerifier. The proof supplies the topological indexing, terminal-edge removal, trace and conflict transport, budget transport and output length bound.

import Definitions.hex_ba.hex_cc.Def_P06_SparseQbfBlockerModel
import Definitions.hex_95.hex_90.Def_P06_DagBitstackVerifierModel
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

namespace SixPlane
open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG

structure Instance where
  c : CNF
  w : Nat
  x : Nat
  hw : 0 < w
  hx : 0 < x

def sparse (c : CNF) (x : Nat) : Instance :=
  ⟨SparseBlocker.compact c x, SparseBlocker.W c, SparseBlocker.X c,
    by unfold SparseBlocker.W SparseBlocker.X; omega, Nat.succ_pos _⟩

namespace Instance
variable (D : Instance)

abbrev Id := Code D.c D.w D.x
abbrev Row := EncodedRow D.c D.w D.x
def table := normalizedRows D.c D.w D.x D.hw D.hx
def sources := D.table.map EncodedRow.source
def start : D.Id := encode D.c D.w D.x (.selectW ⟨0,D.hw⟩)
def sink : D.Id := encode D.c D.w D.x .poison
def rank (a : D.Id) := acyclicRank D.c D.w D.x D.hw D.hx (decode D.c D.w D.x a)
def dest (r : D.Row) (b : Bool) := if b then r.whenTrue else r.whenFalse
def n := D.table.length + (2*D.w + 3*D.x + 1)
abbrev Index := Fin D.n
abbrev Run := TableRun D.c D.w D.x D.hw D.hx D.table

/-- Distinct indices for all actual rows, followed by unused padding.
    Equal ranks do not constrain the tie order. -/
def Numbered (f : D.Id → D.Index) :=
  D.sources.Nodup ∧ (∀ a ∈ D.sources, ∀ b ∈ D.sources, f a = f b → a = b) ∧
  (∀ i : D.Index, i.val < D.table.length ↔ ∃ a ∈ D.sources, f a = i) ∧
  (∀ a ∈ D.sources, ∀ b ∈ D.sources, D.rank b < D.rank a → f a < f b)

/-- A row with no query contributes no edges, regardless of stored successor fields. -/
def graph (f : D.Id → D.Index) (k : Nat) : DAGBits.Graph D.n where
  root i := i = f D.start
  poison i := i = f D.sink
  slot i := i.val < k
  query i v := ∃ r ∈ D.table, f r.source = i ∧ r.label = some v.val
  edge b i j := ∃ r ∈ D.table, f r.source = i ∧ (∃ v, r.label = some v) ∧ f (D.dest r b) = j

noncomputable def word (f : D.Id → D.Index) (k : Nat) :=
  DAGBits.encode D.n (DAGBits.fields (D.graph f k))

def Blocks (k : Nat) := ∃ S : Finset Nat, S.card ≤ k ∧
  ∀ t, D.Run D.start t D.sink → ∃ v ∈ S, Conflict t v

def trace (p : List (D.Index × Bool)) := p.map fun q => (q.1.val,q.2)

def Transport (f : D.Id → D.Index) (k : Nat) :=
  let G := D.graph f k
  DAGBits.Valid G ∧ (DAGBits.slots G).card = k ∧
  (∀ a ∈ D.sources, ∀ t, D.Run a t D.sink ↔
     ∃ p, DAGBits.Path G (f a) p ∧ D.trace p = t) ∧
  (∀ a ∈ D.sources, ∀ p, DAGBits.Path G (f a) p → D.Run a (D.trace p) D.sink) ∧
  (∀ p v, DAGBits.Conflict p v ↔ Conflict (D.trace p) v.val) ∧
  (D.Blocks k ↔ DAGBits.Blocked G) ∧
  (DAGBits.language (D.word f k) ↔ D.Blocks k)

end Instance

/-- A polynomial in clause count and literal occurrences, independent of unused labels. -/
def nodeBound (c : CNF) :=
  5*(2*c.flatten.length+1) + 13*(c.flatten.length+1) +
    (c.length+1)*(c.flatten.length+1) + 5

def bitBound (c : CNF) := nodeBound c + 1 + 6*nodeBound c*nodeBound c

def Statement : Prop :=
  ∀ (c : CNF) (w x : Nat) (hx : x ≤ w), (∀ i ∈ SparseBlocker.labels c, i < w) →
    let D := sparse c x
    let k := D.w + D.x
    ∃ f : D.Id → D.Index, D.Numbered f ∧ D.n ≤ nodeBound c ∧ k ≤ D.n ∧
      (∀ b ≤ D.n, D.Transport f b) ∧
      (D.word f k).length = D.n + 1 + D.n*(6*D.n) ∧
      (D.word f k).length ≤ bitBound c ∧
      (DAGBits.language (D.word f k) ↔ SparseBlocker.Q c w x hx) ∧
      DAGBits.WordContract (D.word f k)

end SixPlane


