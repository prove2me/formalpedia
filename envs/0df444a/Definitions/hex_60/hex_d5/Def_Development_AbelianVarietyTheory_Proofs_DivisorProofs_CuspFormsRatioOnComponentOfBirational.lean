-- Prove2me | Definitions.hex_60.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsRatioOnComponentOfBirational
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsRatioOnComponentOfBirational
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T11:04:56.42419+00:00
-- url     : https://prove2.me/theorems/60d5d6f1-ac80-537f-88e6-f8ef56622ca6
-- title:
--   Cusp Forms Ratio On Component Of Birational
-- statement:
--   Definitions and structural lemmas for Cusp Forms Ratio On Component Of Birational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormsRatioOnComponentOfBirational.lean

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearSystemRatioOfDegreeOfGeneratesByRatiosStatement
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
namespace GlobalTheory.DegVal
end GlobalTheory.DegVal


