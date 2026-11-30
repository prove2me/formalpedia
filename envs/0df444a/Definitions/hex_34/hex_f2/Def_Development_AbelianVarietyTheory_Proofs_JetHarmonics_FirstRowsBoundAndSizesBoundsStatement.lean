-- Prove2me | Definitions.hex_34.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FirstRowsBoundAndSizesBoundsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FirstRowsBoundAndSizesBoundsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T00:57:44.794416+00:00
-- url     : https://prove2.me/theorems/34f2a528-acae-57d6-b816-527abef9a5e4
-- title:
--   First Rows Bound And Sizes Bounds Statement
-- statement:
--   Definitions and structural lemmas for First Rows Bound And Sizes Bounds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FirstRowsBoundAndSizesBoundsStatement.lean

import Mathlib
import Definitions.hex_7d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FirstRowsBoundAndSizesBounds
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth


