-- Prove2me | Definitions.hex_b2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicMatrixFamilyDiagIsUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicMatrixFamilyDiagIsUnit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:28:36.73226+00:00
-- url     : https://prove2.me/theorems/b2da304b-5bc0-52d4-8f04-75263ab7bcdd
-- title:
--   Parabolic Matrix Family Diag Is Unit
-- statement:
--   Definitions and structural lemmas for Parabolic Matrix Family Diag Is Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicMatrixFamilyDiagIsUnit.lean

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
namespace GlobalTheory.FlagPush
end GlobalTheory.FlagPush


