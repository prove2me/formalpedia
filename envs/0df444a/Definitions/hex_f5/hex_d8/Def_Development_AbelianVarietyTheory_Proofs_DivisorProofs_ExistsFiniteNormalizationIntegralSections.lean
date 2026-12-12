-- Prove2me | Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalizationIntegralSections
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalizationIntegralSections
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:37:22.601223+00:00
-- url     : https://prove2.me/theorems/f5d8e34d-f48c-5005-bd34-5579f60a8c72
-- title:
--   Exists Finite Normalization Integral Sections
-- statement:
--   Definitions and structural lemmas for Exists Finite Normalization Integral Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteNormalizationIntegralSections.lean

import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSubRange
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelObjIsoHomSubtype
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
namespace GlobalTheory.Mum
open Scheme.AffineZariskiSite
noncomputable section
end
end GlobalTheory.Mum


