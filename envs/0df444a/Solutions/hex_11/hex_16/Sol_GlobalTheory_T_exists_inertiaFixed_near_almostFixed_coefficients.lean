-- Prove2me | solution 1 for GlobalTheory.T.exists_inertiaFixed_near_almostFixed_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T15:27:47.730704+00:00
-- url     : https://prove2.me/submissions/bd6b54f2-e998-4e53-8155-634e23bb335c

import Mathlib
import Definitions.hex_9b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInertiaFixedNearAlmostFixedCoefficients
import Definitions.hex_8b.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HtCoIOfEq
import Definitions.hex_19.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInertiaFixedNearAlmostFixedCoefficientsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a4.hex_02.Thm_GlobalTheory_PerFix_exists_fixed_near
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l), ∃ c₁ : ℕ, ∀ (k : ℕ) (x : Qbar l), ‖x‖ ≤ 1 →
  (∀ σ : Qbar l ≃ₐ[ℚ_[l]] Qbar l, (∀ b ∈ c.O, σ b = b) → (∀ y : Qbar l, ‖y‖ ≤ 1 → ‖σ y - y‖ < 1) → Cg k (σ x) x) →
  ∃ x' : Qbar l, ‖x'‖ ≤ 1 ∧ GlobalTheory.LambdaValuationPowers.FixIc c x' ∧ Cg (k - c₁) x x' := by
  first | exact @GlobalTheory.PerFix.exists_fixed_near | exact GlobalTheory.PerFix.exists_fixed_near | (intros; apply GlobalTheory.PerFix.exists_fixed_near <;> assumption)
end _root_.GlobalTheory.T
