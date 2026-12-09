-- Prove2me | Definitions.hex_05.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstLengthArchSectionEqSmulOfSameWeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstLengthArchSectionEqSmulOfSameWeightStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T17:58:05.06749+00:00
-- url     : https://prove2.me/theorems/054a021d-68e3-57b5-b67b-36d4b5c2904c
-- title:
--   Const Length Arch Section Eq Smul Of Same Weight Statement
-- statement:
--   Definitions and structural lemmas for Const Length Arch Section Eq Smul Of Same Weight Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstLengthArchSectionEqSmulOfSameWeightStatement.lean

import Mathlib
import Definitions.hex_86.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstLengthArchSectionEqSmulOfSameWeight
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_9c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfNormConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore


