-- Prove2me | solution 2 for SZ.mk_nat_arrow_bool
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:50.570952+00:00
-- url     : https://prove2.me/submissions/290b89bc-2f40-4102-8cef-0d1f6f1478c6

import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
import Mathlib.Algebra.AlgebraicCard
import Mathlib.SetTheory.Cardinal.Continuum
import Definitions.hex_cf.hex_c5.Def_SZ_CoverTree
set_option autoImplicit false
open SZ
open Filter Topology
theorem solution : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
