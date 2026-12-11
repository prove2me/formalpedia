-- Prove2me | Definitions.hex_c3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamSubbundleAffineSectionCriterionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamSubbundleAffineSectionCriterionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:44:40.65637+00:00
-- url     : https://prove2.me/theorems/c3ab56af-554f-5973-8c22-6341da78a1b4
-- title:
--   De Rham Subbundle Affine Section Criterion Statement
-- statement:
--   Definitions and structural lemmas for De Rham Subbundle Affine Section Criterion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamSubbundleAffineSectionCriterionStatement.lean

import Mathlib
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamSubbundleAffineSectionCriterion
import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.DeRham GlobalTheory.DeRhamSheaf


