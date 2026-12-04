-- Prove2me | Definitions.hex_94.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowerSectionNonzeroAtOriginStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowerSectionNonzeroAtOriginStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:29:53.699116+00:00
-- url     : https://prove2.me/theorems/944115cb-79ba-5cc9-b346-6572f13c3c42
-- title:
--   Exists Line Bundle Power Section Nonzero At Origin Statement
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Power Section Nonzero At Origin Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundlePowerSectionNonzeroAtOriginStatement.lean

import Mathlib
import Definitions.hex_09.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowerSectionNonzeroAtOrigin
import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_c5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EndoEqOfSections
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationNonnegIffSpanMultiplicationTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH


