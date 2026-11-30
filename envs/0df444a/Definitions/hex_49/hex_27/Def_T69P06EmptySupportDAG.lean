-- Prove2me | Definitions.hex_49.hex_27.Def_T69P06EmptySupportDAG
-- name    : T69P06EmptySupportDAG
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:14:30.155173+00:00
-- url     : https://prove2.me/theorems/4927de7e-49f3-55d8-9d53-99243378f013
-- title:
--   Finite DAG and explicit AND-routing encoding
-- statement:
--   InputDAG stores a finite edge set and its acyclicity proof. Successor lists are taken from that finite set. EncodedNode separates the unique entry IDs, routing nodes indexed by successor-list suffixes, and per-vertex private constant gates. encodedNodeSet constructs all these nodes; binaryChildren and encodedCircuit build the routing edges and gate labels. wellFormed spells out exact gate equations, value 1, and recursively empty support; isAcyclic and size state the construction's required DAG and linear-size properties. EmptySupportReachabilityTarget quantifies over all inputs and query pairs and includes the iff itself, not as an assumption.
-- source:
--   P06:392; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

namespace EmptySupportDAG

inductive EncodedNode (V : Type*) where
  | entry : V → EncodedNode V
  | route : V → List V → EncodedNode V
  | privateOne : V → EncodedNode V
  deriving DecidableEq

inductive GateKind where
  | constantOne
  | conjunction
  deriving DecidableEq

/-- A finite directed acyclic graph, with its original vertex IDs retained. -/
structure InputDAG (V : Type*) [Fintype V] [DecidableEq V] where
  edges : Finset (V × V)
  acyclic : ∀ v, ¬ Relation.TransGen (fun a b => (a, b) ∈ edges) v v

variable {V : Type*} [Fintype V] [DecidableEq V]

def inputEdge (G : InputDAG V) (a b : V) : Prop := (a, b) ∈ G.edges

noncomputable def successors (G : InputDAG V) (v : V) : List V :=
  ((G.edges.filter fun e => e.1 = v).toList).map Prod.snd

def suffixes : List V → List (List V)
  | [] => [[]]
  | xs@(_ :: rest) => xs :: suffixes rest

def binaryChildren (v : V) : List V → List (EncodedNode V)
  | [] => []
  | [u] => [.entry u, .privateOne v]
  | u :: w :: rest =>
      if rest.isEmpty then [.entry u, .entry w]
      else [.entry u, .route v (w :: rest)]

noncomputable def encodedNodeSet (G : InputDAG V) : Finset (EncodedNode V) :=
  let entries := (Finset.univ : Finset V).image EncodedNode.entry
  let routes := (Finset.univ : Finset V).biUnion fun v =>
    ((suffixes ((successors G v).drop 1)).toFinset.filter fun s => 2 ≤ s.length).image
      fun s => EncodedNode.route v s
  let privateConstants :=
    ((Finset.univ : Finset V).filter fun v => (successors G v).length = 1).image
      EncodedNode.privateOne
  entries ∪ routes ∪ privateConstants

structure EncodedCircuit (V : Type*) [Fintype V] [DecidableEq V] where
  nodes : Finset (EncodedNode V)
  children : EncodedNode V → List (EncodedNode V)
  kind : EncodedNode V → GateKind
  value : EncodedNode V → ZMod 2
  support : EncodedNode V → Finset V

namespace EncodedCircuit
variable (C : EncodedCircuit V)

noncomputable def edgeSet : Finset (EncodedNode V × EncodedNode V) :=
  C.nodes.biUnion fun u =>
    (C.children u).toFinset.image fun v => (u, v)

noncomputable def edge (a b : EncodedNode V) : Prop := (a, b) ∈ C.edgeSet

noncomputable def isAcyclic : Prop :=
  ∀ u, ¬ Relation.TransGen C.edge u u

noncomputable def size : ℕ := C.nodes.card + C.edgeSet.card

def wellFormed : Prop :=
  ∀ u, u ∈ C.nodes →
    match C.kind u with
    | .constantOne =>
        C.children u = [] ∧ C.value u = 1 ∧ C.support u = ∅
    | .conjunction =>
        ∃ a b, C.children u = [a, b] ∧ a ∈ C.nodes ∧ b ∈ C.nodes ∧
          C.value u = C.value a * C.value b ∧
          C.support u = C.support a ∪ C.support b
end EncodedCircuit

variable (G : InputDAG V)

noncomputable def encodedCircuit : EncodedCircuit V where
  nodes := encodedNodeSet G
  children
    | .entry v => binaryChildren v (successors G v)
    | .route v suffix => binaryChildren v suffix
    | .privateOne _ => []
  kind
    | .entry v => if (successors G v).isEmpty then .constantOne else .conjunction
    | .route _ _ => .conjunction
    | .privateOne _ => .constantOne
  value := fun _ => 1
  support := fun _ => ∅

noncomputable def encodedEdge (G : InputDAG V) (a b : EncodedNode V) : Prop :=
  (a, b) ∈ (encodedCircuit G).edgeSet

noncomputable def EmptySupportReachabilityTarget : Prop :=
  ∀ (G : InputDAG V) (s t : V),
    (encodedCircuit G).wellFormed ∧
    (encodedCircuit G).isAcyclic ∧
    (encodedCircuit G).size ≤ 6 * (Fintype.card V + G.edges.card) ∧
    (Relation.ReflTransGen (inputEdge G) s t ↔
      Relation.ReflTransGen (encodedEdge G)
        (EncodedNode.entry s) (EncodedNode.entry t))

end EmptySupportDAG


