-- Prove2me | solution 3 for ThreeSum.BlockSourceEncoding.modulus_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:28.516599+00:00
-- url     : https://prove2.me/submissions/df4ea940-62df-4c4e-8dd7-2e2f2ceecd9b

import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
import Definitions.hex_04.hex_2f.Def_Submission_ThreeSum_LightSourceHistogram
import Definitions.hex_f5.hex_b4.Def_Submission_ThreeSum_BlockSourceEncoding
set_option autoImplicit false
open ThreeSum ThreeSum.BlockSourceEncoding
open Finset BlockEncoding GlobalEncoding LocalCoverBounds LightSourceResidues
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem solution (h J : ℕ) : (modulus h J : ℤ) = globalModulus h J := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold globalModulus; first | rfl | omega | ring | norm_num | simp_all | grind)
