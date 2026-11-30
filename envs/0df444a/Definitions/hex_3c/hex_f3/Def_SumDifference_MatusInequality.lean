-- Prove2me | Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
-- name    : SumDifference_MatusInequality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T20:40:54.331858+00:00
-- url     : https://prove2.me/theorems/3cf369bb-f399-4f88-80ea-39d1659b0c5b
-- title:
--   Matus Inequality
-- statement:
--   Definitions and structural lemmas for Matus Inequality, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
namespace SumsDifferences
namespace NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
noncomputable def HS {n : ℕ} (s : Finset ι) (p : ι → ℝ) (v : Fin n → ι → G)
    (S : Finset (Fin n)) : ℝ :=
  pushEntropy s p (fun i => fun j : Fin n => if j ∈ S then v j i else 0)
def tup {n : ℕ} (v : Fin n → ι → G) (S : Finset (Fin n)) (i : ι) : Fin n → G :=
  fun j => if j ∈ S then v j i else 0
def restr {n : ℕ} (S : Finset (Fin n)) (f : Fin n → G) : Fin n → G :=
  fun j => if j ∈ S then f j else 0
def keyAB (v : Fin 5 → ι → G) (i : ι) : G × G := (v 0 i, v 1 i)
def copyFam (v : Fin 5 → ι → G) : Fin 5 → ι × ι → G :=
  fun j q => if j = 4 then v j q.2 else v j q.1
def cmi {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C : Finset (Fin n)) : ℝ :=
  h (A ∪ C) + h (B ∪ C) - h (A ∪ B ∪ C) - h C
def ingl {n : ℕ} (h : Finset (Fin n) → ℝ) (a b c d : Fin n) : ℝ :=
  -cmi h {a} {b} ∅ + cmi h {a} {b} {c} + cmi h {a} {b} {d} + cmi h {c} {d} ∅
noncomputable def matusExpr (h : Finset (Fin 5) → ℝ) (k : ℕ) (sw : Bool) : ℝ :=
  cmi h {1} {4} {0}
    + (k : ℝ) * ((if sw then ingl h 0 2 1 3 else ingl h 0 1 2 3) + cmi h {0} {4} {1} + cmi h {0} {1} {4})
    + ((k : ℝ) * ((k : ℝ) - 1) / 2) * (cmi h {0} {2} {1} + cmi h {0} {1} {2})
noncomputable def matusL (h : Finset (Fin 5) → ℝ) (k : ℝ) (sw : Bool) : ℝ :=
  (- h {0} + h {0, 1} + h {0, 4} - h {0, 1, 4})
    + k * (if sw then (- h {0} - h {1} - h {2} - h {4} + 2 * h {0, 1} + h {0, 2} + h {0, 3} + h {0, 4} + h {1, 2} - h {1, 3} + 2 * h {1, 4} + h {2, 3} - h {0, 1, 2} - 2 * h {0, 1, 4} - h {0, 2, 3})
      else (- h {0} - 2 * h {1} - h {4} + 2 * h {0, 1} + h {0, 2} + h {0, 3} + h {0, 4} + h {1, 2} + h {1, 3} + 2 * h {1, 4} - h {2, 3} - h {0, 1, 2} - h {0, 1, 3} - 2 * h {0, 1, 4}))
    + (k * (k - 1) / 2) * (- h {1} - h {2} + h {0, 1} + h {0, 2} + 2 * h {1, 2} - 2 * h {0, 1, 2})
end NonShannon
end SumsDifferences


