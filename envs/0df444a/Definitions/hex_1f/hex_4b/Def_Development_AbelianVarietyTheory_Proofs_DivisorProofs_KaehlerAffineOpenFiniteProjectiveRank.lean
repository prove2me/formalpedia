-- Prove2me | Definitions.hex_1f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerAffineOpenFiniteProjectiveRank
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerAffineOpenFiniteProjectiveRank
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:58:29.433201+00:00
-- url     : https://prove2.me/theorems/1f4b7f38-32e9-4146-9459-da2312b998fd
-- title:
--   Kaehler Affine Open Finite Projective Rank
-- statement:
--   Definitions and structural lemmas for Kaehler Affine Open Finite Projective Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerAffineOpenFiniteProjectiveRank.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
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


