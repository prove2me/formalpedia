-- Prove2me | solution 1 for GlobalTheory.TaylorInj.coeff_taylor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:31.4493+00:00
-- url     : https://prove2.me/submissions/f3f6f49d-7349-4ee1-9b85-db5833b36965

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_e5.hex_45.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_taylor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TaylorInj
namespace GlobalTheory.TaylorInj
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ B] {n : ℕ} (ev : A →+* B)
    (ds : Fin n → A → A) (f : A) (α : Fin n →₀ ℕ) :
    coeff α (taylor ev ds f) = (∏ i, ((α i).factorial : ℚ))⁻¹ • ev (iterOp ds α f) := rfl
end GlobalTheory.TaylorInj
