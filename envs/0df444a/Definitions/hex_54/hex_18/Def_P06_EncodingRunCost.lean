-- Prove2me | Definitions.hex_54.hex_18.Def_P06_EncodingRunCost
-- name    : P06_EncodingRunCost
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:03:48.042026+00:00
-- url     : https://prove2.me/theorems/54184c7e-48ca-531a-9a3a-ec404184b87e
-- title:
--   A measured generator for the explicit three-signature encoding
-- statement:
--   Structural scans over supplied vertex and edge lists build the binary and positive clause lists, counting list and edge inspections and data constructors.
-- source:
--   Measured generation of the published explicit three-signature encoding from two supplied lists.

import Definitions.hex_d8.hex_9e.Def_P06_ExplicitThreeSignatureModel

namespace EncodingRunCost
open ExplicitThreeSignature

/-- One unit per data pair, nil or cons constructed and per input list or
edge pair inspected. Atoms (including vertex references), variable access,
control transfers and the work instrumentation itself are not charged. -/
structure Run (α : Type) where
  value : α
  work : ℕ

variable {α β : Type} {n : ℕ}

def atom (a : α) : Run α := ⟨a, 0⟩

def inspect (r : Run α) : Run α := ⟨r.value, r.work + 1⟩

def pair (a : Run α) (b : Run β) : Run (α × β) :=
  ⟨(a.value, b.value), a.work + b.work + 1⟩

def nil : Run (List α) := ⟨[], 1⟩

def cons (a : Run α) (as : Run (List α)) : Run (List α) :=
  ⟨a.value :: as.value, a.work + as.work + 1⟩

def scan (emit : α → Run (List β) → Run (List β)) : List α → Run (List β)
  | [] => inspect nil
  | a :: as => inspect (emit a (scan emit as))

def literal (v : Vertex n) (c : Color) (sign : Bool) : Run (Lit n) :=
  pair (pair (atom v) (atom c)) (atom sign)

def emitVertex (v : Vertex n) (rest : Run (List (List (Lit n)))) :=
  cons (cons (literal v 0 true) (cons (literal v 1 true) (cons (literal v 2 true) nil))) rest

def emitEdge (e : Edge n) (rest : Run (List (Lit n × Lit n))) :=
  match e with
  | (v, w) =>
    let clause := fun c => pair (literal v c false) (literal w c false)
    inspect (cons (clause 0) (cons (clause 1) (cons (clause 2) rest)))

abbrev Formula (n : ℕ) := List (Lit n × Lit n) × List (List (Lit n))

/-- Both lists are inputs; no implicit enumeration or deduplication. -/
def generate (vs : List (Vertex n)) (es : List (Edge n)) : Run (Formula n) :=
  pair (scan emitEdge es) (scan emitVertex vs)

def Satisfiable (f : Formula n) : Prop :=
  ∃ x : Var n → Bool, TwoSignatureReduction.BinaryCoreSat f.1 x ∧
    ∀ row ∈ f.2, ∃ p ∈ row, TwoSignatureReduction.literalValue x p = true

def Statement : Prop :=
  ∀ (n : ℕ) (vs : List (Vertex n)) (es : List (Edge n)),
    (generate vs es).value = (core es, vs.map wide) ∧
    (generate vs es).work = 12 * vs.length + 20 * es.length + 5 ∧
    (generate vs es).work ≤ 20 * (vs.length + es.length) + 5 ∧
    ((∀ v : Vertex n, v ∈ vs) → (∀ e ∈ es, e.1 ≠ e.2) →
      (Satisfiable (generate vs es).value ↔
        ∃ color : Vertex n → Color, ThreeColorEncoding.ProperColoring (adj es) color))

end EncodingRunCost


