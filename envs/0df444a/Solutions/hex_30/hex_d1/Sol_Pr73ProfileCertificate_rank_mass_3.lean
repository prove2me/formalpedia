-- Prove2me | solution 3 for Pr73ProfileCertificate.rank_mass
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:34:47.195877+00:00
-- url     : https://prove2.me/submissions/e85bcada-e41e-4c7c-a192-9bdedb488251

import Definitions.hex_d5.hex_fc.Def_AnalyticEnclosures
import Definitions.hex_15.hex_8f.Def_Pr73ProfileCertificate
set_option autoImplicit true
open Pr73ProfileCertificate
open AnalyticEnclosures
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : (rows.map (fun r => r.width * r.multiplicity)).sum = 77666660475 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rows.map; try unfold r.width; try unfold r.multiplicity; first | rfl | ring | abel | norm_num | simp_all | grind)
