-- Prove2me | Definitions.hex_a0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFixedUnitClassesCentralizerRegular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFixedUnitClassesCentralizerRegular
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T21:00:47.684614+00:00
-- url     : https://prove2.me/theorems/a0eaefb8-50ed-53cd-82a5-059bf56913b2
-- title:
--   Finite Fixed Unit Classes Centralizer Regular
-- statement:
--   Definitions and structural lemmas for Finite Fixed Unit Classes Centralizer Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFixedUnitClassesCentralizerRegular.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Definitions.hex_61.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCentralizerInjectiveCommutantEqStatement
import Definitions.hex_d2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNilpotentCommuteSeparableMinpolyStatement
import Definitions.hex_fd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalNormApproxOfLocalPadicNormStatement
import Definitions.hex_e1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassesFixedUnitsModRatNormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical


