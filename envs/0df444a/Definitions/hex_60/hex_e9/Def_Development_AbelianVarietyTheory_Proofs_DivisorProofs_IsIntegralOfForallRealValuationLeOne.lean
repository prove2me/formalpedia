-- Prove2me | Definitions.hex_60.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForallRealValuationLeOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForallRealValuationLeOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T08:37:59.880403+00:00
-- url     : https://prove2.me/theorems/60e95808-5a55-58f5-8175-cc07f45fc4dd
-- title:
--   Is Integral Of Forall Real Valuation Le One
-- statement:
--   Definitions and structural lemmas for Is Integral Of Forall Real Valuation Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForallRealValuationLeOne.lean

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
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
open IsDedekindDomain IsLocalRing
end GlobalTheory.DegVal


