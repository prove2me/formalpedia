-- Prove2me | solution 1 for GlobalTheory.K5.QDer.exists_qDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:34.642038+00:00
-- url     : https://prove2.me/submissions/20c0bd72-5bc4-43d4-ae43-7660f97250bc

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_8c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_Laurent
import Definitions.hex_88.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQDerivationCompletionZp
import Theorems.hex_4e.hex_d9.Thm_GlobalTheory_K5_QDer_thetaO_qO
import Theorems.hex_49.hex_78.Thm_GlobalTheory_K5_QDer_thetaO_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QDer
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.K5.QDer
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], ∃ D : Derivation ℤ (O0 p) (O0 p), D (qO p) = qO p ∧
    ∀ r : ℤ_[p], D (algebraMap ℤ_[p] (O0 p) r) = 0 := fun p _ =>
  ⟨thetaZ p, thetaO_qO p, thetaO_algebraMap p⟩
end GlobalTheory.K5.QDer
