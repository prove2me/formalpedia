-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:30.204904+00:00
-- url     : https://prove2.me/submissions/ffb47668-05e4-4eba-8fde-e8ede0d583e6

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 8 p ↔ (1 ≤ p.1 ∧ p.2.1 < -2*p.1 ∧ p.2.2 < p.1+p.2.1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
