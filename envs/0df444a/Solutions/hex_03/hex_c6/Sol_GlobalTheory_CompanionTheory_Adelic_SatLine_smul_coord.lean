-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Adelic.SatLine.smul_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:58:37.386299+00:00
-- url     : https://prove2.me/submissions/25897f2b-1d16-4cf5-b1ae-dc777b650461

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b7.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIdealIndexPlaces
import Definitions.hex_bd.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_IntegerSmulEqAlgebraMapSmul
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndex
import Theorems.hex_1e.hex_d8.Thm_GlobalTheory_CompanionTheory_Adelic_SatLine_smul_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Adelic GlobalTheory.CompanionTheory.Adelic.SatLine
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Adelic.SatLine
theorem _root_.solution (c : 𝓞 K) (x : Fin n → K) (i : Fin n) : (c • x) i = (c : K) * x i :=
  smul_field c (x i)
end GlobalTheory.CompanionTheory.Adelic.SatLine
