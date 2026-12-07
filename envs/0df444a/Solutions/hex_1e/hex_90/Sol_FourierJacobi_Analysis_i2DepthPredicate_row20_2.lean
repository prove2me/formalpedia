-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:33.855197+00:00
-- url     : https://prove2.me/submissions/02999f60-2c98-42da-9149-47a9c440e1eb

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 20 c ↔ (c = 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
