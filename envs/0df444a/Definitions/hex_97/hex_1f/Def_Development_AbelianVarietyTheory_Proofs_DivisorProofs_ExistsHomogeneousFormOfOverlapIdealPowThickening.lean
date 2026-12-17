-- Prove2me | Definitions.hex_97.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousFormOfOverlapIdealPowThickening
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousFormOfOverlapIdealPowThickening
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:04:01.838332+00:00
-- url     : https://prove2.me/theorems/971f5e76-2d84-54d8-982e-7fd64e245915
-- title:
--   Exists Homogeneous Form Of Overlap Ideal Pow Thickening
-- statement:
--   Definitions and structural lemmas for Exists Homogeneous Form Of Overlap Ideal Pow Thickening, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomogeneousFormOfOverlapIdealPowThickening.lean

import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_34.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningTowerLiftedRatiosGenerateSurjectiveStatement
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningTowerLiftedRatiosProjectiveRelationsStatement
import Definitions.hex_ec.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormChartChangeCoeffIdealPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FormalAlg.JFrac
open MvPolynomial
end GlobalTheory.FormalAlg.JFrac


