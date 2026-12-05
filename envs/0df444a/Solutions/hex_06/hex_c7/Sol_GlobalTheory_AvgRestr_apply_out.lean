-- Prove2me | solution 1 for GlobalTheory.AvgRestr.apply_out
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:10:36.981907+00:00
-- url     : https://prove2.me/submissions/54760d9b-c481-44b3-bc2d-6cbd5ef7ccda

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_5c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
import Definitions.hex_6a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConst
import Definitions.hex_61.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupAverageComponentwiseSubgroupEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.AvgRestr
theorem solution {H : Type} [Group H] (u : H → ℂ) (x : H) : u ((x : H ⧸ rStab u).out) = u x := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (rStab u) x
  rw [hk]
  exact k.2 x
