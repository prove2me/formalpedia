-- Prove2me | Definitions.hex_19.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorValueAddEndomorphismsCubicalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorValueAddEndomorphismsCubicalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:03:25.539878+00:00
-- url     : https://prove2.me/theorems/19b32efc-b5b6-59ef-9e26-551525d965a6
-- title:
--   Rosati Generator Value Add Endomorphisms Cubical Statement
-- statement:
--   Definitions and structural lemmas for Rosati Generator Value Add Endomorphisms Cubical Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorValueAddEndomorphismsCubicalStatement.lean

import Mathlib
import Definitions.hex_a5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorValueAddEndomorphismsCubical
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


