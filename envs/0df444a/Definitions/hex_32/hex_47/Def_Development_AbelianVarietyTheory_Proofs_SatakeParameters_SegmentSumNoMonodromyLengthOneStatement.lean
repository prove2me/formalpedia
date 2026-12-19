-- Prove2me | Definitions.hex_32.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentSumNoMonodromyLengthOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentSumNoMonodromyLengthOneStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:05:11.440804+00:00
-- url     : https://prove2.me/theorems/32478eea-5322-511a-bc16-4a0ce3d80683
-- title:
--   Segment Sum No Monodromy Length One Statement
-- statement:
--   Definitions and structural lemmas for Segment Sum No Monodromy Length One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SegmentSumNoMonodromyLengthOneStatement.lean

import Mathlib
import Definitions.hex_ad.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentSumNoMonodromyLengthOne
import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_21.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NoMonodromyOfMemWeilDeligneListSum
import Definitions.hex_c0.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedNeBotOfIsSubquotient
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaAndZelevinskyPolynomialRing
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BernsteinZelevinskyFinitenessHolds
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


