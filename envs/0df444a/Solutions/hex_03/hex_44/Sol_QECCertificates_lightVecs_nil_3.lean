-- Prove2me | solution 3 for QECCertificates.lightVecs_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:38.329922+00:00
-- url     : https://prove2.me/submissions/91846196-d87b-4fda-8c68-00b65a4da183

module
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
public import Definitions.hex_aa.hex_6e.Def_LeanPool_QECCertificates_GF2_WeightEnum
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (w : ℕ) : lightVecs 0 w = [0] := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
