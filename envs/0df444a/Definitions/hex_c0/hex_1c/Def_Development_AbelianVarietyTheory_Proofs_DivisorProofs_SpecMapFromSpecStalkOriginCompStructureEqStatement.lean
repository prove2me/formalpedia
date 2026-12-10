-- Prove2me | Definitions.hex_c0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecMapFromSpecStalkOriginCompStructureEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecMapFromSpecStalkOriginCompStructureEqStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T16:30:12.167825+00:00
-- url     : https://prove2.me/theorems/c01cc735-0896-5de7-aaf4-d2300b4ebefc
-- title:
--   Spec Map From Spec Stalk Origin Comp Structure Eq Statement
-- statement:
--   Definitions and structural lemmas for Spec Map From Spec Stalk Origin Comp Structure Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecMapFromSpecStalkOriginCompStructureEqStatement.lean

import Mathlib
import Definitions.hex_1d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecMapFromSpecStalkOriginCompStructureEq
import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory


