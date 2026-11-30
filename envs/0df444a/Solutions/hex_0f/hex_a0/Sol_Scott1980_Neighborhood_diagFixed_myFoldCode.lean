-- Prove2me | solution 1 for Scott1980.Neighborhood.diagFixed_myFoldCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:47:58.076121+00:00
-- url     : https://prove2.me/submissions/d981288d-1eec-4ea9-991d-cf5cbef64c78

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
import Theorems.hex_cb.hex_ec.Thm_Scott1980_Neighborhood_myFold_diagFixed
import Theorems.hex_d5.hex_22.Thm_Scott1980_Neighborhood_myFoldCode_eq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)
namespace Scott1980.Neighborhood
theorem _root_.solution {a : ApproximableMap V V}
    (hqChar : ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1)
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) (c : ℕ) :
    DiagFixed P a (myFoldCode P qChar cons c) := by
  rw [myFoldCode_eq]
  exact myFold_diagFixed hqChar hcons (decodeList c)
end Scott1980.Neighborhood
