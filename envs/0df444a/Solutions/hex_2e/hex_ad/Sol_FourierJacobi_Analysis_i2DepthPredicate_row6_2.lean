-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:26.2983+00:00
-- url     : https://prove2.me/submissions/fbf00e2c-bbb3-4a7c-85d9-a78835b8094b

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 6 c ↔ (2 ≤ c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
