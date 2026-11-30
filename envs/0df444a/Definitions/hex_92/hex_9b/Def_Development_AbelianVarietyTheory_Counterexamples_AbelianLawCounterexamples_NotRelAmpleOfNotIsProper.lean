-- Prove2me | Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_NotRelAmpleOfNotIsProper
-- name    : Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_NotRelAmpleOfNotIsProper
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:48:57.973054+00:00
-- url     : https://prove2.me/theorems/929bd559-5e1f-57fd-ba1d-c6ee4f80da1b
-- title:
--   Not Rel Ample Of Not Is Proper
-- statement:
--   Definitions and structural lemmas for Not Rel Ample Of Not Is Proper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/NotRelAmpleOfNotIsProper.lean

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperHomOfRelAmple
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.Inh
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PolTest
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
end GlobalTheory.PolTest


