-- Prove2me | Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendCompletion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendCompletion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:09:13.581078+00:00
-- url     : https://prove2.me/theorems/f20a4a6a-a69a-5b31-b452-3b4c81e9806b
-- title:
--   Extend Completion
-- statement:
--   Definitions and structural lemmas for Extend Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendCompletion.lean

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_bb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PadicIntermediateFieldIntRingCompleteDvr
import Definitions.hex_63.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueStalkHomPadicAlgClosureValuationStatement
import Definitions.hex_83.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineOpenFiniteTypeIntOfModelStatement
import Definitions.hex_d7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkNoetherianPadicImageFiniteExtensionStatement
import Definitions.hex_a6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalHomAdicCompletionExtendStatement
import Definitions.hex_77.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionRingHomExtPadicAlgClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.ClassicalPt
end GlobalTheory.ClassicalPt


