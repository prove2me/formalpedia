-- Prove2me | Definitions.hex_91.hex_65.Def_P06_LocalANDIncidenceModel
-- name    : P06_LocalANDIncidenceModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:48:11.819697+00:00
-- url     : https://prove2.me/theorems/916559b3-5556-5a05-b8d4-b7785317871c
-- title:
--   Three-clause local encoding of pairwise AND outputs
-- statement:
--   Defines separate vertex-input and edge-output variables, the three explicit clauses for each edge, exact existential AND projection and the incidence tree decomposition width contract.
-- source:
--   Attach one three-variable bag for each edge to a source bag containing its endpoints, and one leaf bag for each of its three clauses. Prove exact AND semantics and the finite tree-decomposition axioms.

import Definitions.hex_42.hex_c6.Def_P06_ANDEncodingTreewidthModel

namespace PairLocal
open TreewidthEncoding MarkedIncidence ANDEncodingTreewidth
universe u v w

variable {V E : Type*}

def inputPort (v : V) : V ⊕ E := .inl v
def outputPort (e : E) : V ⊕ E := .inr e

def clauses (s t : E → V) (c : E × Fin 3) : List ((V ⊕ E) × Bool) :=
  let e := c.1
  if c.2 = 0 then [(inputPort (s e), false), (inputPort (t e), false), (outputPort e, true)]
  else if c.2 = 1 then [(inputPort (s e), true), (outputPort e, false)]
  else [(inputPort (t e), true), (outputPort e, false)]

def Exact : Prop :=
  ∀ {V E : Type*} (s t : E → V),
    Function.Injective (inputPort : V → V ⊕ E) ∧
    Function.Injective (outputPort : E → V ⊕ E) ∧
    ActualPorts.ExactEncoding s t inputPort outputPort (clauses s t)

def WidthBound : Prop :=
  ∀ {V E T : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype T] [DecidableEq T] (s t : E → V)
    (D : FiniteTreeDecomposition (sourceGraph s t) T),
    ∃ (T' : Type) (_ : Fintype T') (_ : DecidableEq T')
      (D' : FiniteTreeDecomposition (occurrenceGraph (clauses s t)) T'),
      D'.width ≤ max D.width 3

def Statement : Prop := Exact.{u,v} ∧ WidthBound.{u,v,w}

end PairLocal


