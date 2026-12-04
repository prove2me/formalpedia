-- Prove2me | solution 1 for GlobalTheory.HermTools.IsFull.latRank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:11:19.285669+00:00
-- url     : https://prove2.me/submissions/1ee098ae-be28-48a3-b02f-bad83d4ca032

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords
import Definitions.hex_a6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndepBaseChange
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
import Theorems.hex_31.hex_e5.Thm_GlobalTheory_Vanishing_H0_finrank_top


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
open GlobalTheory GlobalTheory.HermTools
open NumberField
variable {K E : Type*} [Field K] [Field E] {X X' : Type*} [AddCommGroup X] [Module K X] [AddCommGroup X']
  [Module E X'] {j : K →+* E} (ι : X →ₛₗ[j] X')
variable [Module (𝓞 K) X] [IsScalarTower (𝓞 K) K X] [Module (𝓞 E) X'] [IsScalarTower (𝓞 E) E X']
variable {ι} {M : Submodule (𝓞 K) X}
namespace GlobalTheory.HermTools
namespace IsFull
theorem _root_.solution [NumberField K] (h : IsFull M) : ReciprocityTheory.GeometryOfNumbersTheory.latRank K M = Module.finrank K X := by
  rw [ReciprocityTheory.GeometryOfNumbersTheory.latRank, h.span, finrank_top]
end IsFull
end GlobalTheory.HermTools
