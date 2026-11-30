-- Prove2me | solution 1 for GlobalTheory.PointStepCompare.exists_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:53:15.382257+00:00
-- url     : https://prove2.me/submissions/655042b2-cc90-4c96-adc3-6cdde94a12f7

import Mathlib
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_1f.hex_27.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
import Definitions.hex_a8.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SpansOverField
import Definitions.hex_58.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedHermitianSpace
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesInhabited
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPosOfTensorPos
import Definitions.hex_89.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPosHermOfPositive
import Theorems.hex_47.hex_9d.Thm_GlobalTheory_PointStepCompare_pairing_append
import Theorems.hex_4c.hex_82.Thm_GlobalTheory_PointStepCompare_isPosHerm_of_positive
import Theorems.hex_69.hex_d8.Thm_GlobalTheory_PointStepCompare_exists_eq_sum_eval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointStepCompare
open NumberField IsLocalRing ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.PairingFromOuterAgreement
open GlobalTheory.IndefiniteRowSideFullHecke.BalancedHermitianSpace (Bil leastExponent IsIntegralFn IsPositiveFn IsBalancedSpace evalSum)
variable (E : Type) [Field E] [NumberField E]
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
variable [IsCMField E]
variable {S : Submodule ℝ (Bil X)}
variable [Module.Free ℤ X] [Module.Finite ℤ X]
namespace GlobalTheory.PointStepCompare
theorem _root_.solution (hS : IsBalancedSpace E S) (l : S →ₗ[ℝ] ℝ) (hi : IsIntegralFn S l)
    (hp : IsPositiveFn S l) : ∃ (n : ℕ) (x x' : Fin n → X), IsPosHerm E (outer E x x') ∧
      ∀ β : S, l β = pairing (fun a c => (β : Bil X) a c) x x' := by
  obtain ⟨m, x, x', hx⟩ := exists_eq_sum_eval X S (fun γ hγ => (hS γ).2
    ⟨fun a c => hγ _ _ _ _ fun β hβ => ((hS β).1 hβ).1 a c,
      fun e a c => hγ _ _ _ _ fun β hβ => ((hS β).1 hβ).2 e a c⟩) l hi
  exact ⟨_, _, _, isPosHerm_of_positive E hS fun γ h1 h2 => hx γ ▸ hp γ h1 h2,
    fun β => by rw [pairing_append _ ((hS _).1 β.2).1, hx]⟩
end GlobalTheory.PointStepCompare
