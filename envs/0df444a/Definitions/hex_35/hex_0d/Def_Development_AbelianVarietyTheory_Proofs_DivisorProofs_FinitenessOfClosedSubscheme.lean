-- Prove2me | Definitions.hex_35.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitenessOfClosedSubscheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitenessOfClosedSubscheme
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:43:10.62288+00:00
-- url     : https://prove2.me/theorems/350d9fa8-e86c-57b5-9b8d-7b5948a76955
-- title:
--   Finiteness Of Closed Subscheme
-- statement:
--   Definitions and structural lemmas for Finiteness Of Closed Subscheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitenessOfClosedSubscheme.lean

import Mathlib
import Definitions.hex_9e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreKilled
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_0a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagonalPullbackBaseChange
import Definitions.hex_7a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KernelFiniteFlatHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.KernelRepFinite
end GlobalTheory.KernelRepFinite


