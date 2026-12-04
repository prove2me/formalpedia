-- Prove2me | Definitions.hex_a8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctionFieldMapDoubleSpaceGenericPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctionFieldMapDoubleSpaceGenericPoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:27:18.485983+00:00
-- url     : https://prove2.me/theorems/a8666367-17d1-5dac-801e-d4757c02b20e
-- title:
--   Exists Function Field Map Double Space Generic Point
-- statement:
--   Definitions and structural lemmas for Exists Function Field Map Double Space Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFunctionFieldMapDoubleSpaceGenericPoint.lean

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagPush
end GlobalTheory.FlagPush


