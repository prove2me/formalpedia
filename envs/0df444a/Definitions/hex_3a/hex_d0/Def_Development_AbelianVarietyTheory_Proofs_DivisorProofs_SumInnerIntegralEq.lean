-- Prove2me | Definitions.hex_3a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerIntegralEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerIntegralEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T07:26:46.187584+00:00
-- url     : https://prove2.me/theorems/3ad03ae0-632e-564b-b3e9-b676c9417830
-- title:
--   Sum Inner Integral Eq
-- statement:
--   Definitions and structural lemmas for Sum Inner Integral Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumInnerIntegralEq.lean

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTMul
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeIntegratedOperatorRangesPolynomialStatement
import Definitions.hex_97.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraceSumInnerOfRangeLe
import Definitions.hex_e2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoeffVectorsLieInFiniteDimensionalSmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace
namespace GlobalTheory.PsCo.Pc3
end GlobalTheory.PsCo.Pc3
end


