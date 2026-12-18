-- Prove2me | Definitions.hex_28.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartDescendsOfThetaTermsRatios
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartDescendsOfThetaTermsRatios
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T03:00:11.33748+00:00
-- url     : https://prove2.me/theorems/2882ad25-fbe8-576c-8b28-28fd55a89d09
-- title:
--   Abelian Part Descends Of Theta Terms Ratios
-- statement:
--   Definitions and structural lemmas for Abelian Part Descends Of Theta Terms Ratios, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianPartDescendsOfThetaTermsRatios.lean

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_48.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianPartModelOverSubfieldStatement
import Definitions.hex_31.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsDefinedOverSubfieldAbelianModelStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
namespace GlobalTheory.USep
end GlobalTheory.USep


