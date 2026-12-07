-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:26.595744+00:00
-- url     : https://prove2.me/submissions/71c44eee-58db-4b1e-be90-4e04c369ca9a

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 12 c ↔ (True) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
