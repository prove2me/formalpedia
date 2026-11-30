-- Prove2me | solution 1 for GlobalTheory.T.weilOperator_theta_translate_shift_prime_to_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:53.182155+00:00
-- url     : https://prove2.me/submissions/3146f03e-1df4-4d05-8bba-f41cf392903a

import Mathlib
import Definitions.hex_1a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeilOperatorThetaTranslateShiftPrimeToQ
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_5a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeilOperatorThetaTranslateShiftPrimeToQStatement
import Theorems.hex_02.hex_e0.Thm_GlobalTheory_MomOne_ShiftComp_main
import Theorems.hex_45.hex_e9.Thm_GlobalTheory_MomOne_TranslateLaw_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d q : ℕ) [Fact q.Prime] (M : Mdl q) (ω : ℂ_[q]) (θ : ℂ → ℂ), d.Prime → d % 16 = 7 → Split d q → IsOK d M.L → M.MChart ω → IsTh d θ → (∀ (n : ℕ) (y : ℂ), Good M.ι d n 1 y → M.ι (kap1 d 1 y) ^ (q ^ n) = 1 ∧ M.At ω (M.ι (kap1 d 1 y)) y) → ∀ (t y : ℂ) (n s : ℕ), Nat.Coprime s q → InOK d ((s : ℂ) * t) → Good M.ι d n s y → M.ι (kap1 d 1 y) ^ (q ^ n) = 1 ∧ hat M.ι (C ω * logS) (W1 d y (U1 d t θ)) = shiftS (M.ι (kap1 d 1 y)) (hat M.ι (C ω * logS) (U1 d t θ)) := by
  first | exact @GlobalTheory.MomOne.TranslateLaw.main | exact GlobalTheory.MomOne.TranslateLaw.main | (intros; apply GlobalTheory.MomOne.TranslateLaw.main <;> assumption)
end _root_.GlobalTheory.T
