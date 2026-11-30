-- Prove2me | solution 1 for GlobalTheory.LeviUnip.uinv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:19:16.801722+00:00
-- url     : https://prove2.me/submissions/899ce785-1f77-488a-ad21-a78969e04e68

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagStabilizerMulInvLeviComponentMemUnipotent
import Theorems.hex_95.hex_6b.Thm_GlobalTheory_LeviUnip_umul
import Theorems.hex_b1.hex_b3.Thm_GlobalTheory_LeviUnip_uone
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm UJ Jm_mul_self Jm_conjTranspose)
open GlobalTheory GlobalTheory.LeviUnip
variable {n n₀ a : ℕ} {j : Fin a → ℕ}
namespace GlobalTheory.LeviUnip
theorem _root_.solution {ε : Fin n → Bool} (g : UJ ε) : uMat g⁻¹ * uMat g = 1 := by rw [← umul, inv_mul_cancel, uone]
end GlobalTheory.LeviUnip
