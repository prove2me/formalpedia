-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:34.213075+00:00
-- url     : https://prove2.me/submissions/9639fe28-affc-4f4a-ac08-59ecfb679cea

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 22 c ↔ (2 ≤ c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
