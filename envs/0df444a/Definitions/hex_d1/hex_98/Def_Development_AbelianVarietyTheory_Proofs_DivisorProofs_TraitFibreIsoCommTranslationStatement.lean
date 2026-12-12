-- Prove2me | Definitions.hex_d1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitFibreIsoCommTranslationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitFibreIsoCommTranslationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:55:28.682447+00:00
-- url     : https://prove2.me/theorems/d198d3ce-e508-579f-98c5-b79472460ddc
-- title:
--   Trait Fibre Iso Comm Translation Statement
-- statement:
--   Definitions and structural lemmas for Trait Fibre Iso Comm Translation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitFibreIsoCommTranslationStatement.lean

import Mathlib
import Definitions.hex_1b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitFibreIsoCommTranslation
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


