-- Prove2me | Definitions.hex_a6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGrowthLeImageDegreeLowerWeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGrowthLeImageDegreeLowerWeightStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T22:07:21.732893+00:00
-- url     : https://prove2.me/theorems/a6abc7b3-f3c8-5acd-b06e-88a002f7f094
-- title:
--   Cusp Form Growth Le Image Degree Lower Weight Statement
-- statement:
--   Definitions and structural lemmas for Cusp Form Growth Le Image Degree Lower Weight Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormGrowthLeImageDegreeLowerWeightStatement.lean

import Mathlib
import Definitions.hex_c9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGrowthLeImageDegreeLowerWeight
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp GlobalTheory.DegVal GlobalTheory.CovTop ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal NNReal


