-- Prove2me | Definitions.hex_e7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SectionValuePulledBackAlongGroupMap
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SectionValuePulledBackAlongGroupMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:33:16.432188+00:00
-- url     : https://prove2.me/theorems/e76a8899-e150-5630-bfcc-5caa98a6ade8
-- title:
--   Section Value Pulled Back Along Group Map
-- statement:
--   Definitions and structural lemmas for Section Value Pulled Back Along Group Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SectionValuePulledBackAlongGroupMap.lean

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HeckeEx.SvPull
end GlobalTheory.HeckeEx.SvPull


