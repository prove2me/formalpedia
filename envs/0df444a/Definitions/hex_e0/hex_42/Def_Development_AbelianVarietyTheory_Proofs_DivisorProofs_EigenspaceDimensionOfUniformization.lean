-- Prove2me | Definitions.hex_e0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspaceDimensionOfUniformization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspaceDimensionOfUniformization
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:03:39.478127+00:00
-- url     : https://prove2.me/theorems/e0422390-0dc0-54bd-a335-9b4c96eea938
-- title:
--   Eigenspace Dimension Of Uniformization
-- statement:
--   Definitions and structural lemmas for Eigenspace Dimension Of Uniformization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenspaceDimensionOfUniformization.lean

import Mathlib
import Definitions.hex_56.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpDerEigenIff
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieTypeOfUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
namespace GlobalTheory.UPel.HT.LieType
open GlobalTheory.UPel.HT
end GlobalTheory.UPel.HT.LieType


