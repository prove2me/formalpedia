-- Prove2me | solution 2 for OptimalAffinity.oa2x2_inverseWitness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:14:44.61656+00:00
-- url     : https://prove2.me/submissions/190b1eaa-1b0e-4107-a245-ec64299ca255

module
public import Mathlib
public import Definitions.hex_45.hex_8b.Def_proofs_OptimalAffinity_Source
set_option autoImplicit true
@[expose] public section
public section
open OptimalAffinity
theorem solution :
    (-1 : ℤ) * 1 + 2 * 1 = 1 ∧
    (-1 : ℤ) * 2 + 2 * 1 = 0 ∧
    (1 : ℤ) * 1 + (-1) * 1 = 0 ∧
    (1 : ℤ) * 2 + (-1) * 1 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
