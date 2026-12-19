-- Prove2me | Definitions.hex_d8.hex_9e.Def_P06_ExplicitThreeSignatureModel
-- name    : P06_ExplicitThreeSignatureModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T19:24:56.37924+00:00
-- url     : https://prove2.me/theorems/d89e1063-0568-5402-b969-f05c3b30df30
-- title:
--   Explicit graph-to-three-signature CNF encoding
-- statement:
--   A list of undirected graph edges is expanded into three all-negative binary clauses per edge and one positive triple per vertex; the signatures are those of the published binary-core position-signature model.
-- source:
--   Connect the published abstract three-color encoding to the actual finite-list binary-core and position-signature model, with explicit edge and triple enumeration.

import Definitions.hex_ac.hex_3a.Def_P06_ThreeColorSignatureEncoding
import Definitions.hex_9f.hex_9f.Def_P06_TwoSignatureQuotientModel

noncomputable section
open scoped Classical

namespace ExplicitThreeSignature
abbrev Vertex (n : ℕ) := Fin n
abbrev Color := Fin 3
abbrev Var (n : ℕ) := Vertex n × Color
abbrev Lit (n : ℕ) := TwoSignatureReduction.Literal (Var n)
abbrev Edge (n : ℕ) := Vertex n × Vertex n

def adj {n : ℕ} (edges : List (Edge n)) (v w : Vertex n) : Prop :=
  (v,w) ∈ edges ∨ (w,v) ∈ edges

def negClause {n : ℕ} (e : Edge n) (c : Color) : Lit n × Lit n :=
  (((e.1,c),false), ((e.2,c),false))

def core {n : ℕ} (edges : List (Edge n)) : List (Lit n × Lit n) :=
  edges.flatMap (fun e => (List.finRange 3).map (negClause e))

def pos {n : ℕ} (v : Vertex n) (c : Color) : Lit n := ((v,c),true)

def wide {n : ℕ} (v : Vertex n) : List (Lit n) :=
  (List.finRange 3).map (pos v)


def Statement : Prop :=
  ∀ (n : ℕ) (edges : List (Edge n)),
    (∀ e ∈ edges, e.1 ≠ e.2) →
    (core edges).length = 3 * edges.length ∧
    (∀ v : Vertex n, (wide v).length = 3) ∧
    (∃ x : Var n → Bool, TwoSignatureReduction.BinaryCoreSat (core edges) x) ∧
    (TwoSignatureReduction.WideFormulaSat (core edges) wide ↔
      ∃ color : Vertex n → Color, ThreeColorEncoding.ProperColoring (adj edges) color) ∧
    (∀ v : Vertex n, ∀ c : Color,
      TwoSignatureReduction.CoreUnaryPossible (core edges) (pos v c)) ∧
    (∀ (v w : Vertex n) (c d : Color),
      TwoSignatureReduction.PositionSignature (core edges) wide v (pos v c)
        (some (w, pos w d)) ↔ adj edges v w ∧ c = d) ∧
    (∀ v : Vertex n, (∃ w, adj edges v w) →
      Function.Injective (fun c : Color =>
        TwoSignatureReduction.PositionSignature (core edges) wide v (pos v c))) ∧
    (∀ v : Vertex n, (¬ ∃ w, adj edges v w) → ∀ c d : Color,
      TwoSignatureReduction.PositionSignature (core edges) wide v (pos v c) =
        TwoSignatureReduction.PositionSignature (core edges) wide v (pos v d))

end ExplicitThreeSignature


