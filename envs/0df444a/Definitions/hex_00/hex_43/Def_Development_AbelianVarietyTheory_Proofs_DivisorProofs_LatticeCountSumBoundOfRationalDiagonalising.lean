-- Prove2me | Definitions.hex_00.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCountSumBoundOfRationalDiagonalising
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCountSumBoundOfRationalDiagonalising
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T22:20:01.743753+00:00
-- url     : https://prove2.me/theorems/0043a08c-3386-597d-a900-d97241f03498
-- title:
--   Lattice Count Sum Bound Of Rational Diagonalising
-- statement:
--   Definitions and structural lemmas for Lattice Count Sum Bound Of Rational Diagonalising, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCountSumBoundOfRationalDiagonalising.lean

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralTupleLatticeCountBoundStatement
import Definitions.hex_89.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCmFieldEqTwoMulTotallyRealSubfieldStatement
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorBoundMatrixMulStatement
import Definitions.hex_b0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledEmbeddingNormBoundHostFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
end GlobalTheory


