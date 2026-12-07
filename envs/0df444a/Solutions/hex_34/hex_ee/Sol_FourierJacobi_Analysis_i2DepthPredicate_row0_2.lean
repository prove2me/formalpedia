-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:22.346509+00:00
-- url     : https://prove2.me/submissions/05778dc0-fa49-4c5b-b3ec-206e2f55f327

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 0 c ↔ (True) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
