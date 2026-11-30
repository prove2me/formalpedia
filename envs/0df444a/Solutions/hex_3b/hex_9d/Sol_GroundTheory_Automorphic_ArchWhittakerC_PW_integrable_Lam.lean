-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.PW.integrable_Lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:33:02.985246+00:00
-- url     : https://prove2.me/submissions/15b874b7-427c-4f89-a94b-ae0d2a9678b3

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
import Theorems.hex_d7.hex_1c.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_integrable_of_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}
namespace GroundTheory.Automorphic.ArchWhittakerC.PW
theorem _root_.solution (hg : Continuous g) (q : ℤ) {f : U2 → ℂ} (hf : Continuous f) :
    Integrable (fun k => f k * detU k ^ q * g k) μK :=
  integrable_of_continuous ((hf.mul (continuous_detU_zpow q)).mul hg)
end GroundTheory.Automorphic.ArchWhittakerC.PW
