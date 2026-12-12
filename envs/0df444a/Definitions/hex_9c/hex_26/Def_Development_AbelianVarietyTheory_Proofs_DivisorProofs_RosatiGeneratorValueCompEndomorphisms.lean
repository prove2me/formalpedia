-- Prove2me | Definitions.hex_9c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorValueCompEndomorphisms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorValueCompEndomorphisms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:42:01.737806+00:00
-- url     : https://prove2.me/theorems/9c264dbc-4421-502e-9ab9-f7f4e47fe689
-- title:
--   Rosati Generator Value Comp Endomorphisms
-- statement:
--   Definitions and structural lemmas for Rosati Generator Value Comp Endomorphisms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorValueCompEndomorphisms.lean

import Mathlib
import Definitions.hex_14.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalTau
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
end GlobalTheory


