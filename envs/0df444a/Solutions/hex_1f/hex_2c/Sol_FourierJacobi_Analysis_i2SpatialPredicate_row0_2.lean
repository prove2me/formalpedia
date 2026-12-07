-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:03:09.95777+00:00
-- url     : https://prove2.me/submissions/df14c23b-5ff2-4071-b632-caa48a8b51d8

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 0 p ↔ (2 ≤ p.1 ∧ -2*p.1 ≤ p.2.1 ∧ -p.1 ≤ p.2.2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
