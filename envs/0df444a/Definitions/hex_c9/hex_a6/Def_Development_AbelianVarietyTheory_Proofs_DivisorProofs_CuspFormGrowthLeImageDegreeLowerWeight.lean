-- Prove2me | Definitions.hex_c9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGrowthLeImageDegreeLowerWeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGrowthLeImageDegreeLowerWeight
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T16:06:29.427721+00:00
-- url     : https://prove2.me/theorems/c9a6ed15-ae96-5869-b644-523a59249256
-- title:
--   Cusp Form Growth Le Image Degree Lower Weight
-- statement:
--   Definitions and structural lemmas for Cusp Form Growth Le Image Degree Lower Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormGrowthLeImageDegreeLowerWeight.lean

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfGrowthOn
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegralityStatement
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGrowthOnComponentNsmulStatement
import Definitions.hex_52.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentFunctionFieldFgStatement
import Definitions.hex_6b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsRatioOnComponentOfBirationalStatement
import Definitions.hex_fe.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralInConeDegreeOfValuativeBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp GlobalTheory.DegVal GlobalTheory.CovTop ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal NNReal
namespace GlobalTheory.DegVal
end GlobalTheory.DegVal


