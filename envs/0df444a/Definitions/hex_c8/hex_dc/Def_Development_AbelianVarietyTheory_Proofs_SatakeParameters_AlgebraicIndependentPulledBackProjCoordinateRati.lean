-- Prove2me | Definitions.hex_c8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraicIndependentPulledBackProjCoordinateRati
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraicIndependentPulledBackProjCoordinateRati
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:51:15.89724+00:00
-- url     : https://prove2.me/theorems/c8dc021a-4b3b-5be9-bbac-e9d09b412fa3
-- title:
--   Algebraic Independent Pulled Back Proj Coordinate Rati
-- statement:
--   Definitions and structural lemmas for Algebraic Independent Pulled Back Proj Coordinate Rati, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraicIndependentPulledBackProjCoordinateRati.lean

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PD.XCover
namespace GlobalTheory.PD.XCover
attribute [local instance] MvPolynomial.gradedAlgebra
end GlobalTheory.PD.XCover


