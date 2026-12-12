-- Prove2me | Definitions.hex_51.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulOfMulAtDominantPairCommGroupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulOfMulAtDominantPairCommGroupStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:09:22.767318+00:00
-- url     : https://prove2.me/theorems/51afc507-6a19-5a6b-b8f0-e767e83d4904
-- title:
--   Mul Of Mul At Dominant Pair Comm Group Statement
-- statement:
--   Definitions and structural lemmas for Mul Of Mul At Dominant Pair Comm Group Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulOfMulAtDominantPairCommGroupStatement.lean

import Mathlib
import Definitions.hex_f8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulOfMulAtDominantPairCommGroup
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfIsDominant
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


