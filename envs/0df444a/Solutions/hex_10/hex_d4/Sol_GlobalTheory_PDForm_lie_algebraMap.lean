-- Prove2me | solution 1 for GlobalTheory.PDForm.lie_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:48:37.908462+00:00
-- url     : https://prove2.me/submissions/598909e3-d098-43e0-aed3-c1956c88261d

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_b4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationContractionLieDerivativeDeRhamRules
import Theorems.hex_78.hex_84.Thm_GlobalTheory_PDForm_ctr_algebraMap
import Theorems.hex_f0.hex_15.Thm_P2M_GlobalTheory_PDForm_ctr___11b004c5bc04
import Theorems.hex_ec.hex_bc.Thm_GlobalTheory_PDForm_lie_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (v : Derivation R B B)
namespace GlobalTheory.PDForm
theorem _root_.solution (b : B) : lie v (algebraMap B (DR R B) b) = algebraMap B (DR R B) (v b) := by
  rw [lie_apply, ctr_algebraMap, map_zero, zero_add, dDR_algebraMap, ctr_ι,
    Derivation.liftKaehlerDifferential_comp_D]
end GlobalTheory.PDForm
