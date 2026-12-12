-- Prove2me | Definitions.hex_55.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSurjectiveCoverFromOpens
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSurjectiveCoverFromOpens
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:49:22.819809+00:00
-- url     : https://prove2.me/theorems/551072ba-f314-5b2e-bb21-8ae2cd5a68f2
-- title:
--   Exists Finite Surjective Cover From Opens
-- statement:
--   Definitions and structural lemmas for Exists Finite Surjective Cover From Opens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSurjectiveCoverFromOpens.lean

import Mathlib
import Definitions.hex_c8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.ZH GlobalTheory.UPoinc GlobalTheory.UCovSep
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FinCover
end GlobalTheory.FinCover


