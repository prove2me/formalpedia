-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_seminorm_polynomial_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:34:47.793677+00:00
-- url     : https://prove2.me/submissions/cd544549-8f95-4ceb-98c9-ef8a1ce88f5c

import Mathlib
import Definitions.hex_31.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSeminormPolynomialGrowth
import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_6c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSeminormPolynomialGrowthStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_85.hex_ca.Thm_GlobalTheory_SchrPairingGrowth_seminorm_schrSch_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) (f : 𝓢(V, ℂ)), ∀ k m : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ w : V × V, SchwartzMap.seminorm ℂ k m (GlobalTheory.SchrPairing.schrSch hP w f) ≤ C * (1 + ‖w‖) ^ N := by
  first | exact @GlobalTheory.SchrPairingGrowth.seminorm_schrSch_le | exact GlobalTheory.SchrPairingGrowth.seminorm_schrSch_le | (intros; apply GlobalTheory.SchrPairingGrowth.seminorm_schrSch_le <;> assumption)
end _root_.GlobalTheory.T
