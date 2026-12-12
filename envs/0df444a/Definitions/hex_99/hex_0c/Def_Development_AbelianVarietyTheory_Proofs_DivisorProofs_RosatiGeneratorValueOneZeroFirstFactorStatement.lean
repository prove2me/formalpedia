-- Prove2me | Definitions.hex_99.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorValueOneZeroFirstFactorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorValueOneZeroFirstFactorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:33:46.360379+00:00
-- url     : https://prove2.me/theorems/990c43f4-9f39-57d0-9f2c-45b9746b6189
-- title:
--   Rosati Generator Value One Zero First Factor Statement
-- statement:
--   Definitions and structural lemmas for Rosati Generator Value One Zero First Factor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorValueOneZeroFirstFactorStatement.lean

import Mathlib
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorValueOneZeroFirstFactor
import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two


