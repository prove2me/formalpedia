-- Prove2me | solution 2 for Pr73ProfileCertificate.rank_mass
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:54.309569+00:00
-- url     : https://prove2.me/submissions/8614f46c-d20a-4d50-8fd4-ef8536b71dd7

import Definitions.hex_d5.hex_fc.Def_AnalyticEnclosures
import Definitions.hex_15.hex_8f.Def_Pr73ProfileCertificate
set_option autoImplicit true
open Pr73ProfileCertificate
open AnalyticEnclosures
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : (rows.map (fun r => r.width * r.multiplicity)).sum = 77666660475 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
