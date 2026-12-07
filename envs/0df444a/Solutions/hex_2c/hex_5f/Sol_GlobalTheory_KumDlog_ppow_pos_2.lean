-- Prove2me | solution 2 for GlobalTheory.KumDlog.ppow_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:26:51.787372+00:00
-- url     : https://prove2.me/submissions/56c75fc5-bc32-4853-bbd0-7fab33c224f1

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
theorem solution (n : ℕ) : 0 < p ^ n := by 
  exact pow_pos (Fact.out : Nat.Prime p).pos n
