-- Prove2me | Definitions.hex_80.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralDifferenceZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralDifferenceZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:43:32.853021+00:00
-- url     : https://prove2.me/theorems/805cb0ec-161b-5762-b13d-84b70bbf75ef
-- title:
--   Tendsto Mixed Integral Difference Zero
-- statement:
--   Definitions and structural lemmas for Tendsto Mixed Integral Difference Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoMixedIntegralDifferenceZero.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_ea.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPotentialTruncationStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionLogGrowthStatement
import Definitions.hex_cf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialPshLimitStatement
import Definitions.hex_41.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionConvergesLocallyStatement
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section
namespace GlobalTheory.ArDegIndep.MixLimit
end GlobalTheory.ArDegIndep.MixLimit
namespace GlobalTheory.ArDegIndep.MixLimit
open GlobalTheory.Mean4O.InterpFam
end GlobalTheory.ArDegIndep.MixLimit


