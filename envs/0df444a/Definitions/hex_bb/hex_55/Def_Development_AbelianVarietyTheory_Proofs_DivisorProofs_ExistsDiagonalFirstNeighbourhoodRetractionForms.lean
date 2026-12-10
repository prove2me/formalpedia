-- Prove2me | Definitions.hex_bb.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalFirstNeighbourhoodRetractionForms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalFirstNeighbourhoodRetractionForms
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T13:08:58.152487+00:00
-- url     : https://prove2.me/theorems/bb55902b-11f8-51b2-b088-fd5cf8c113bb
-- title:
--   Exists Diagonal First Neighbourhood Retraction Forms
-- statement:
--   Definitions and structural lemmas for Exists Diagonal First Neighbourhood Retraction Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagonalFirstNeighbourhoodRetractionForms.lean

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormQuotientClassEqOfRelDifferences
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormsMapOfDividedPowerDerivationStatement
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers TrivSqZeroExt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm
open GlobalTheory.CrysConn
namespace GlobalTheory.PDForm.Nbhd
open GlobalTheory.SmoothLift
attribute [local instance] opK isCentral_K isTower_K
end GlobalTheory.PDForm.Nbhd


