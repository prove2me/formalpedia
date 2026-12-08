-- Prove2me | solution 3 for SelectedProfileCertificate.rank_mass
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:34:58.60303+00:00
-- url     : https://prove2.me/submissions/f1acbce0-7577-416f-ae4d-956c1b84bdb2

import Definitions.hex_d5.hex_fc.Def_AnalyticEnclosures
import Definitions.hex_3d.hex_d6.Def_SelectedProfileCertificate
set_option autoImplicit true
open SelectedProfileCertificate
open AnalyticEnclosures
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : (rows.map (fun r => r.width * r.multiplicity)).sum = 78860441550 := by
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
