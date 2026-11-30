-- Prove2me | solution 1 for GlobalTheory.T.inverseAdelicThetaTransform_rapid_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:58:59.691182+00:00
-- url     : https://prove2.me/submissions/8325f751-f00e-472f-8be5-905a4b895437

import Mathlib
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay
import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_06.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecayStatement
import Theorems.hex_19.hex_1f.Thm_GlobalTheory_InvDecay_invV_decay


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) [Invertible (2 : AF F)] (ψ : AddChar (AF F) ℂ) (lam : InfinitePlace F → ℝ) (ν : Measure (AF F)), Ctx ψ lam ν (half F N) → ∀ 𝓓 : Set (Fin N → AF F), IsAddFundamentalDomain (ratSub F N) 𝓓 (muV N ν) → muV N ν 𝓓 = 1 → ∀ 𝒱 : Set (VA F N → ℂ), (∀ f ∈ 𝒱, QuasiV ψ f ∧ ∃ C : ℝ, ∀ w, ‖f w‖ ≤ C) → (∀ f ∈ 𝒱, ∀ M : ℝ →+ VA F N, IsRealLine M → ∃ f' ∈ 𝒱, ∀ x, HasDerivAt (fun t : ℝ => invV ψ ν 𝓓 (heisV ψ (M t) f) x) (invV ψ ν 𝓓 f' x) 0) → ∀ f ∈ 𝒱, ∀ (x : Fin N → AF F) (k : ℕ), ∃ C : ℝ, ∀ t : Fin N → mixedEmbedding.mixedSpace F, ‖t‖ ^ k * ‖invV ψ ν 𝓓 f (x + embR t)‖ ≤ C := by
  first | exact @GlobalTheory.InvDecay.invV_decay | exact GlobalTheory.InvDecay.invV_decay | (intros; apply GlobalTheory.InvDecay.invV_decay <;> assumption)
end _root_.GlobalTheory.T
