-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:07:44.770558+00:00
-- url     : https://prove2.me/submissions/f1f3175e-571d-423f-a3f7-b8215f736aed

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 20 p ↔ (p.1 ≤ 0 ∧ p.2.1 < -1 ∧ p.2.1 ≤ p.2.2 ∧ 2*p.2.2 = p.2.1-2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
