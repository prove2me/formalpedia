-- Prove2me | Definitions.hex_9f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSumStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T17:05:57.885821+00:00
-- url     : https://prove2.me/theorems/9f841040-9cae-598f-ba64-f30b4541ca37
-- title:
--   Cover Fourier Coeff Eq Finite Fourier Sum Statement
-- statement:
--   Definitions and structural lemmas for Cover Fourier Coeff Eq Finite Fourier Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CoverFourierCoeffEqFiniteFourierSumStatement.lean

import Mathlib
import Definitions.hex_56.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CoverFourierCoeffEqFiniteFourierSum
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict


