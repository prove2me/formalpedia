-- Prove2me | Definitions.hex_7a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleSpaceSectionIntersectionNumberEqBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleSpaceSectionIntersectionNumberEqBase
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T12:42:27.547519+00:00
-- url     : https://prove2.me/theorems/7aaf9de2-838b-5cd1-89c0-99dfd69f9915
-- title:
--   Double Space Section Intersection Number Eq Base
-- statement:
--   Definitions and structural lemmas for Double Space Section Intersection Number Eq Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleSpaceSectionIntersectionNumberEqBase.lean

import Mathlib
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_b3.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackCartierDivisorBundleEq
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
namespace GlobalTheory.FlagPush
end GlobalTheory.FlagPush


