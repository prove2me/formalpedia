-- Prove2me | solution 1 for GlobalTheory.T.twisted_conj_of_twistedNorm_eq_GL_one_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:30:42.419823+00:00
-- url     : https://prove2.me/submissions/688206b4-4853-454d-993b-d2e42dd4395f

import Mathlib
import Definitions.hex_0a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjOfTwistedNormEqGLOneUnramified
import Mathlib
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_4b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjOfTwistedNormEqGLOneUnramifiedStatement
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_LKMid_exists_sig_twisted_conj_of_nrmG_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), 0 < r → ∀ δ δ' : GL (Fin 1) (Qr p r), nrmG (GlobalTheory.LKLoc.sig p (Q0 p) 1 r) r δ = nrmG (GlobalTheory.LKLoc.sig p (Q0 p) 1 r) r δ' → ∃ h : GL (Fin 1) (Qr p r), δ' = h⁻¹ * δ * GlobalTheory.LKLoc.sig p (Q0 p) 1 r h := by
  first | (exact @GlobalTheory.LKMid.exists_sig_twisted_conj_of_nrmG_eq) | (exact GlobalTheory.LKMid.exists_sig_twisted_conj_of_nrmG_eq) | (intros; apply GlobalTheory.LKMid.exists_sig_twisted_conj_of_nrmG_eq  <;> assumption)
end _root_.GlobalTheory.T
