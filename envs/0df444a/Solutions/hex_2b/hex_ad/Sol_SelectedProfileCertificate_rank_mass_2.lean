-- Prove2me | solution 2 for SelectedProfileCertificate.rank_mass
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:54.295899+00:00
-- url     : https://prove2.me/submissions/97944964-ae51-4193-9b9c-469a7a4b30a4

import Definitions.hex_d5.hex_fc.Def_AnalyticEnclosures
import Definitions.hex_3d.hex_d6.Def_SelectedProfileCertificate
set_option autoImplicit true
open SelectedProfileCertificate
open AnalyticEnclosures
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : (rows.map (fun r => r.width * r.multiplicity)).sum = 78860441550 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
