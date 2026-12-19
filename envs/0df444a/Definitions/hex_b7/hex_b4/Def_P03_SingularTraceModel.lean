-- Prove2me | Definitions.hex_b7.hex_b4.Def_P03_SingularTraceModel
-- name    : P03_SingularTraceModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:43:48.961084+00:00
-- url     : https://prove2.me/theorems/b7b4853d-4d47-57f2-a639-3f143a179423
-- title:
--   Singular pairs and trace parity for two-by-two binary matrices
-- statement:
--   A two-by-two matrix over F₂ is represented by four Boolean entries in row order. The model defines entrywise XOR addition, trace, determinant, the identity and zero matrices, the condition that M and M+I are both singular, and finite list sums.
-- source:
--   The normalized three-matrix trace argument from P03, extended by induction to arbitrary finite lists with repetitions allowed.

import Std
namespace P13A.P03
structure M where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
def add (m n : M) : M :=
  ⟨m.a ^^ n.a, m.b ^^ n.b, m.c ^^ n.c, m.d ^^ n.d⟩
def tr (m : M) : Bool := m.a ^^ m.d
def det (m : M) : Bool := (m.a && m.d) ^^ (m.b && m.c)
def I : M := ⟨true, false, false, true⟩
def Z : M := ⟨false, false, false, false⟩

def singularPair (m : M) : Prop := det m = false ∧ det (add m I) = false

def matrixSum (xs : List M) : M := xs.foldl add Z

def SingularTraceStatement : Prop :=
  (∀ m : M, singularPair m → tr m = true) ∧
  (∀ xs : List M, (∀ m ∈ xs, singularPair m) →
    (tr (matrixSum xs) = true ↔ xs.length % 2 = 1) ∧
    (xs.length % 2 = 1 → matrixSum xs ≠ Z)) ∧
  (∀ x y z : M, singularPair x → singularPair y → singularPair z → add (add x y) z ≠ Z)

end P13A.P03


