-- Prove2me | Definitions.hex_9b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorMovedToTraitSideStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorMovedToTraitSideStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:05:16.755101+00:00
-- url     : https://prove2.me/theorems/9b382afb-5293-5719-bd19-551ff3a5039b
-- title:
--   Exists Generator Moved To Trait Side Statement
-- statement:
--   Definitions and structural lemmas for Exists Generator Moved To Trait Side Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorMovedToTraitSideStatement.lean

import Mathlib
import Definitions.hex_87.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorMovedToTraitSide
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


