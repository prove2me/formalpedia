-- Prove2me | Definitions.hex_40.hex_f5.Def_SumDifference_CompanionInequality
-- name    : SumDifference_CompanionInequality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:01:31.163123+00:00
-- url     : https://prove2.me/theorems/40f5dfe4-8f4b-46cc-aec0-c291ad68c6da
-- title:
--   Companion Inequality
-- statement:
--   Definitions and structural lemmas for Companion Inequality, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CompanionInequality.lean

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
namespace SumsDifferences
namespace NonShannon
universe u v
variable {ι G : Type*} [DecidableEq G] [Zero G]
def jidx : Fin 5 → Fin 5 := ![0, 1, 2, 3, 2]
def jointFam (v : Fin 5 → ι → G) : Fin 5 → ι → G × G := fun j i => (v (jidx j) i, v 4 i)
noncomputable def compL (h : Finset (Fin 5) → ℝ) (k : ℝ) (sw : Bool) : ℝ :=
  (- h {4} + h {0, 4} + h {1, 4} - h {0, 1, 4})
    + k * (if sw then (- 2 * h {0} - h {1} - h {2} + 3 * h {0, 1} + h {0, 2} + h {0, 3} + h {0, 4} + h {1, 2} - h {1, 3} + h {1, 4} + h {2, 3} - h {0, 1, 2} - 2 * h {0, 1, 4} - h {0, 2, 3})
      else (- 2 * h {0} - 2 * h {1} + 3 * h {0, 1} + h {0, 2} + h {0, 3} + h {0, 4} + h {1, 2} + h {1, 3} + h {1, 4} - h {2, 3} - h {0, 1, 2} - h {0, 1, 3} - 2 * h {0, 1, 4}))
    + (k * (k - 1) / 2) * (- h {0} - h {1} + 2 * h {0, 1} + h {0, 2} + h {1, 2} - 2 * h {0, 1, 2})
end NonShannon
end SumsDifferences


