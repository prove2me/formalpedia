-- Prove2me | Definitions.hex_9b.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelLowerBoundNefPlusAmple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelLowerBoundNefPlusAmple
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T07:21:16.154481+00:00
-- url     : https://prove2.me/theorems/9b208532-336d-50d2-a549-d9cb19c6ee83
-- title:
--   Arith Hilbert Samuel Lower Bound Nef Plus Ample
-- statement:
--   Definitions and structural lemmas for Arith Hilbert Samuel Lower Bound Nef Plus Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelLowerBoundNefPlusAmple.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_f4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCountRadiusOneLowerBoundAmpleSemiPosStatement
import Definitions.hex_ad.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorOfNefFibresAmpleStatement
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundAlongResidues
import Definitions.hex_53.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOnFiniteFieldFibresPowTens
import Definitions.hex_2c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsBaseBundlesAndTrivial
import Definitions.hex_65.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsHermitianLineBundlePow
import Definitions.hex_f5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermPairWithSectionsRepresentsTensor
import Definitions.hex_b5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveNonnegCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
namespace GlobalTheory.HSNef
end GlobalTheory.HSNef


