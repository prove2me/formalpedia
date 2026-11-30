-- Prove2me | solution 1 for GlobalTheory.LvT.LocF.incf_f_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:46:19.094209+00:00
-- url     : https://prove2.me/submissions/354189b6-f929-4168-a32d-805c20add6b7

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Theorems.hex_6a.hex_55.Thm_GlobalTheory_LvT_LocF_incf_res_q
import Theorems.hex_27.hex_72.Thm_GlobalTheory_LvT_LocF_incf_q_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LocF
theorem _root_.solution (p : PP Lc n) {x : Fin n → Lc.K} (h : x ∈ p.1.L) : p.1.f ((q : Lc.K) • x) = 0 := by
  rw [incf_q_smul, p.2.smul _ _ h, incf_res_q, zero_mul]
end GlobalTheory.LvT.LocF
