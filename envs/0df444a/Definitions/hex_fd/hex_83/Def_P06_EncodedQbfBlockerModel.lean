-- Prove2me | Definitions.hex_fd.hex_83.Def_P06_EncodedQbfBlockerModel
-- name    : P06_EncodedQbfBlockerModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T13:22:32.893481+00:00
-- url     : https://prove2.me/theorems/fd83e557-d75b-5f59-979c-4e2dd9e026a9
-- title:
--   Finite table-driven query DAG model
-- statement:
--   Published query-root graph definitions extended with explicit normalized rows and a table-lookup run relation. The result proves bounded conflict blocking iff finite QBF and records finite table coverage, sink, closure, and rank properties.
-- source:
--   P06 query-DAG research artifacts and the published P06_QueryRootReductionModel definition; no bit-runtime claim.

import Definitions.hex_df.hex_c1.Def_P06_QueryRootReductionModel
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

def normalizeNode (cnf : CNF) (w x : Nat) (n : Graph cnf w x) : Graph cnf w x :=
  if query cnf w x n = none then terminalTarget cnf w x n else n

def compressedNext (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) (b : Bool) : Graph cnf w x :=
  normalizeNode cnf w x (next cnf w x hw hx n b)

/-- Decode the explicit disjoint-sum node code without choice. -/
def decode (cnf : CNF) (w x : Nat) : Code cnf w x → Graph cnf w x
  | .inl i => .selectW i
  | .inr (.inl i) => .selectPair i
  | .inr (.inr (.inl (i, false))) => .forceFirst i
  | .inr (.inr (.inl (i, true))) => .forceSecond i
  | .inr (.inr (.inr (.inl (i, k)))) =>
      if k = 0 then .pairFirstZero i else if k = 1 then .pairSecondZero i
      else if k = 2 then .pairFirstOne i else .pairSecondOne i
  | .inr (.inr (.inr (.inr (.inl i)))) => .mainX i
  | .inr (.inr (.inr (.inr (.inr (.inl (i, false, b)))))) => .mainMarkerFirst i b
  | .inr (.inr (.inr (.inr (.inr (.inl (i, true, b)))))) => .mainMarkerSecond i b
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))) => .grid i j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
      if k = 0 then .exitZ else if k = 1 then .ordinaryPositive
      else if k = 2 then .ordinaryNegative else .poison

def enumerateCodes (cnf : CNF) (w x : Nat) : List (Code cnf w x) :=
  (List.finRange w).map Sum.inl ++
  (List.finRange x).map (fun i => Sum.inr (Sum.inl i)) ++
  ((List.finRange w).product [false, true]).map
    (fun p => Sum.inr (Sum.inr (Sum.inl p))) ++
  ((List.finRange x).product (List.finRange 4)).map
    (fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) ++
  (List.finRange x).map
    (fun i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) ++
  ((List.finRange x).product ([false, true].product [false, true])).map
    (fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))) ++
  ((List.finRange (cnf.length + 1)).product (List.finRange (maxWidth cnf + 1))).map
    (fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))) ++
  (List.finRange 4).map (terminalCode cnf w x)

structure EncodedRow (cnf : CNF) (w x : Nat) where
  source : Code cnf w x
  label : Option Nat
  whenFalse : Code cnf w x
  whenTrue : Code cnf w x

def encodedRow (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (c : Code cnf w x) : EncodedRow cnf w x :=
  let n := decode cnf w x c
  ⟨c, query cnf w x n,
    encode cnf w x (compressedNext cnf w x hw hx n false),
    encode cnf w x (compressedNext cnf w x hw hx n true)⟩

def encodedRows (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    List (EncodedRow cnf w x) :=
  (enumerateCodes cnf w x).map (encodedRow cnf w x hw hx)

inductive EncodedRun (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    Graph cnf w x → List (Nat × Bool) → Graph cnf w x → Prop
  | stop (n : Graph cnf w x) (hq : query cnf w x n = none) :
      EncodedRun cnf w x hw hx n [] (normalizeNode cnf w x n)
  | step (n : Graph cnf w x) (v : Nat) (b : Bool)
      (n' dest : Graph cnf w x) (rest : List (Nat × Bool))
      (hq : query cnf w x n = some v)
      (hn : compressedNext cnf w x hw hx n b = n')
      (hr : EncodedRun cnf w x hw hx n' rest dest) :
      EncodedRun cnf w x hw hx n ((v, b) :: rest) dest

def normalizedCodes (cnf : CNF) (w x : Nat) : List (Code cnf w x) :=
  (enumerateCodes cnf w x).filter fun c =>
    decide (normalizeNode cnf w x (decode cnf w x c) = decode cnf w x c)

def normalizedRows (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    List (EncodedRow cnf w x) :=
  (normalizedCodes cnf w x).map (encodedRow cnf w x hw hx)

/-- Runs query transitions only by looking up the actual source row. -/
inductive TableRun (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (table : List (EncodedRow cnf w x)) :
    Code cnf w x → List (Nat × Bool) → Code cnf w x → Prop where
  | stop (row : EncodedRow cnf w x) (hrow : row ∈ table) (hlabel : row.label = none) :
      TableRun cnf w x hw hx table row.source [] row.source
  | step (row : EncodedRow cnf w x) (v : Nat) (b : Bool)
      (rest : List (Nat × Bool)) (dest : Code cnf w x)
      (hrow : row ∈ table) (hlabel : row.label = some v)
      (hrun : TableRun cnf w x hw hx table
        (if b then row.whenTrue else row.whenFalse) rest dest) :
      TableRun cnf w x hw hx table row.source ((v, b) :: rest) dest

def P06_EncodedQbfBlockerModel (cnf : CNF) (w x : Nat) : Type :=
  Graph cnf w x

end QueryDAG.ExplicitReductionDAG


