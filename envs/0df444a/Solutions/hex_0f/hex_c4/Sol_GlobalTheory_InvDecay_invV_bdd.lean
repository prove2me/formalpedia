-- Prove2me | solution 1 for GlobalTheory.InvDecay.invV_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:50:41.459151+00:00
-- url     : https://prove2.me/submissions/5e26fd80-1d02-4fcf-a2a4-9849441605c6

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real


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
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.InvDecay
theorem _root_.solution {N : ℕ} [Invertible (2 : AF F)] {ψ : AddChar (AF F) ℂ} (hψ : ∀ x, ‖ψ x‖ = 1) {ν : Measure (AF F)}
    {𝓓 : Set (Fin N → AF F)} (h1 : muV N ν 𝓓 = 1) {f : VA F N → ℂ} {C : ℝ} (hC : ∀ w, ‖f w‖ ≤ C)
    (z : Fin N → AF F) : ‖invV ψ ν 𝓓 f z‖ ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := muV N ν) (s := 𝓓)
    (f := fun y => f (z, y) * ψ (-(⅟(2 : AF F) * (z ⬝ᵥ y)))) (C := C) (by rw [h1]; exact ENNReal.one_lt_top)
    (fun y _ => by rw [norm_mul, hψ, mul_one]; exact hC _)
  rw [Measure.real, h1, ENNReal.toReal_one, mul_one] at this
  exact this
end GlobalTheory.InvDecay
