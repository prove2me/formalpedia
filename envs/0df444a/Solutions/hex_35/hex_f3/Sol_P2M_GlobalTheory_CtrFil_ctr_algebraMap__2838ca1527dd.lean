-- Prove2me | solution 1 for P2M_GlobalTheory_CtrFil_ctr_algebraMap__2838ca1527dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:13:10.556817+00:00
-- url     : https://prove2.me/submissions/8279f3de-9cdc-47a4-abdc-aed087252afa

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration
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
open GlobalTheory GlobalTheory.CtrFil
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
namespace GlobalTheory.CtrFil
theorem _root_.solution (v : Derivation R B B) (b : B) : ctr v (algebraMap B (DR R B) b) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap _ _ b
end GlobalTheory.CtrFil
