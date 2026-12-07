-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:49.790927+00:00
-- url     : https://prove2.me/submissions/31c09442-a76c-4add-8559-a52ce7d5b46f

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 12 p ↔ (p.1 = -1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
