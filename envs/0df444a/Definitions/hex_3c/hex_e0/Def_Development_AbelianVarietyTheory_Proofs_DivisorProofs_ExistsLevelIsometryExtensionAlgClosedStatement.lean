-- Prove2me | Definitions.hex_3c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelIsometryExtensionAlgClosedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelIsometryExtensionAlgClosedStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:13:48.327274+00:00
-- url     : https://prove2.me/theorems/3ce01f38-7d5a-5a8f-b1f7-5f3f09aefcf9
-- title:
--   Exists Level Isometry Extension Alg Closed Statement
-- statement:
--   Definitions and structural lemmas for Exists Level Isometry Extension Alg Closed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelIsometryExtensionAlgClosedStatement.lean

import Mathlib
import Definitions.hex_69.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelIsometryExtensionAlgClosed
import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LowDat GlobalTheory.LowFilt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


