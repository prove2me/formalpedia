-- Prove2me | Definitions.hex_99.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoRestrictAlongSectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoRestrictAlongSectionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:13:06.193495+00:00
-- url     : https://prove2.me/theorems/99d55cf2-593e-55d7-bfe5-d389573ac8be
-- title:
--   Exists Line Bundle Iso Restrict Along Section Statement
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Iso Restrict Along Section Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleIsoRestrictAlongSectionStatement.lean

import Mathlib
import Definitions.hex_47.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoRestrictAlongSection
import Definitions.hex_b7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportSymmetricLiftsThetaGroupTraitImports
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
open GlobalTheory.Mum GlobalTheory.ThetaMove


