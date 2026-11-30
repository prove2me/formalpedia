-- Prove2me | Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfSurjectiveProjectiveConstRank
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfSurjectiveProjectiveConstRank
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:32.96524+00:00
-- url     : https://prove2.me/theorems/17b5fa45-9ece-5f9a-89a3-6cc7510c18c6
-- title:
--   Injective Of Surjective Projective Const Rank
-- statement:
--   Definitions and structural lemmas for Injective Of Surjective Projective Const Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfSurjectiveProjectiveConstRank.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer


