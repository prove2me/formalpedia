-- Prove2me | solution 1 for GlobalTheory.PointStepCompare.isBalancedSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:24:01.063333+00:00
-- url     : https://prove2.me/submissions/93ee304f-98f0-4a49-84de-f354d3c51788

import Mathlib
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_1f.hex_27.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
import Definitions.hex_a8.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SpansOverField
import Definitions.hex_58.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedHermitianSpace
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesInhabited
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPosOfTensorPos
import Definitions.hex_89.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPosHermOfPositive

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
variable {S : FormSpaces} {φ : FormValues S}
namespace GlobalTheory.PointStepCompare
theorem _root_.solution (hS : AreBalancedSpaces S) (E : Type) [Field E] [NumberField E] [IsCMField E]
    {cj : E → E} (hcj : ∀ c : 𝓞 E, (bar E c : E) = cj c) (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y] :
    IsBalancedSpace E (S E cj Y) := by
  intro β
  rw [hS]
  refine and_congr Iff.rfl ⟨fun h c => h c _ (hcj c), fun h c c' hc => ?_⟩
  obtain rfl : c' = bar E c := RingOfIntegers.ext (hc.trans (hcj c).symm)
  exact h c
end GlobalTheory.PointStepCompare
