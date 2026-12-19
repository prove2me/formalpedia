-- Prove2me | Definitions.hex_f2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeStatementOfInputs
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeStatementOfInputs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T14:42:54.138948+00:00
-- url     : https://prove2.me/theorems/f2664578-263a-51a9-8b4c-97233275a3d6
-- title:
--   Slope Statement Of Inputs
-- statement:
--   Definitions and structural lemmas for Slope Statement Of Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeStatementOfInputs.lean

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_a8.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesY
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_db.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMeanStatement
import Definitions.hex_20.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamMinusHodgeTateGoodPrimesStatement
import Definitions.hex_75.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeTateDifferenceKilledStatement
import Definitions.hex_e2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportional
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
namespace GlobalTheory.CovHt.SlopeTrue
end GlobalTheory.CovHt.SlopeTrue


