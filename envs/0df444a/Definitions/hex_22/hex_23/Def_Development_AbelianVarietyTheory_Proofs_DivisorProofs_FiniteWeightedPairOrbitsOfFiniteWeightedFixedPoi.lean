-- Prove2me | Definitions.hex_22.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeightedPairOrbitsOfFiniteWeightedFixedPoi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeightedPairOrbitsOfFiniteWeightedFixedPoi
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T15:44:43.917031+00:00
-- url     : https://prove2.me/theorems/2223c0ca-1166-5708-829c-afecb643ad6b
-- title:
--   Finite Weighted Pair Orbits Of Finite Weighted Fixed Poi
-- statement:
--   Definitions and structural lemmas for Finite Weighted Pair Orbits Of Finite Weighted Fixed Poi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteWeightedPairOrbitsOfFiniteWeightedFixedPoi.lean

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_c3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrbitsCxFNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
namespace GlobalTheory.CxUnfold
end GlobalTheory.CxUnfold


