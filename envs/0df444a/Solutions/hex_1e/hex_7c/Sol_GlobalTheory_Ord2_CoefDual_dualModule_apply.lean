-- Prove2me | solution 1 for GlobalTheory.Ord2.CoefDual.dualModule_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T12:27:13.59062+00:00
-- url     : https://prove2.me/submissions/304a681a-e53e-4566-9c04-38074fb67d5b

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_de.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefDualFreeRankOne
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.HV
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.CoefDual
variable (l : ℕ) [Fact l.Prime] (c : Coef l)
namespace GlobalTheory.Ord2.CoefDual
theorem _root_.solution (a : c.O) (f : c.O →ₗ[ℤ_[l]] ℤ_[l]) (x : c.O) :
    (letI := dualModule l c; a • f) x = f (a * x) := rfl
end GlobalTheory.Ord2.CoefDual
