-- Prove2me | solution 1 for GlobalTheory.LocalData.norm_ratCast_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:41:52.966978+00:00
-- url     : https://prove2.me/submissions/a3fc8851-e985-468d-8e10-8ac5bedc34cc

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_61.hex_ba.Thm_GlobalTheory_LocalData_norm_natCast_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.LocalData
theorem _root_.solution [CharZero K] (h : ‖(l : K)‖ < 1) {q : ℚ} (hq : ‖(q : ℚ_[l])‖ ≤ 1) :
    ‖(q : K)‖ ≤ 1 := by
  rw [Rat.cast_def, norm_div, norm_natCast_eq_one l h (not_dvd_den l hq), div_one]
  exact IsUltrametricDist.norm_intCast_le_one K _
end GlobalTheory.LocalData
