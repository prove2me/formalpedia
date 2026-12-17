-- Prove2me | Definitions.hex_e2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportional
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportional
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:32:57.072281+00:00
-- url     : https://prove2.me/theorems/e2c350ec-6e48-5699-a6b2-642e7cafb7fa
-- title:
--   Weights Sum To Volume Proportional
-- statement:
--   Definitions and structural lemmas for Weights Sum To Volume Proportional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightsSumToVolumeProportional.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongerPublishedHypothesesImplyStatement
import Definitions.hex_f3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntersectionPolynomialStatement
import Definitions.hex_5d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedBoundaryDivisorSumStatement
import Definitions.hex_92.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialPowerEqOfIntegralPointsStatement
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
noncomputable section
namespace GlobalTheory.CompPropObj
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs
end GlobalTheory.CompPropObj


