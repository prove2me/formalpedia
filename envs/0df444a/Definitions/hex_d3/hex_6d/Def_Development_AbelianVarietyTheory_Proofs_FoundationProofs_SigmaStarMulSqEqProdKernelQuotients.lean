-- Prove2me | Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarMulSqEqProdKernelQuotients
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarMulSqEqProdKernelQuotients
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:57:20.517195+00:00
-- url     : https://prove2.me/theorems/d36d51b5-abc0-5485-bc89-ad336b337d7e
-- title:
--   Sigma Star Mul Sq Eq Prod Kernel Quotients
-- statement:
--   Definitions and structural lemmas for Sigma Star Mul Sq Eq Prod Kernel Quotients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarMulSqEqProdKernelQuotients.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaEqProdSigmaStarSquareQuotient
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsogenyFibresEvenThetaSigmaStarSquareQuotient
import Definitions.hex_77.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEntireOfLocallyDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open Filter Topology
noncomputable section
namespace GlobalTheory.EvenTheta.MulLat
variable {Λ : AddSubgroup ℂ}
end GlobalTheory.EvenTheta.MulLat
namespace GlobalTheory.EvenTheta.MulLat
variable {Λ : AddSubgroup ℂ}
end GlobalTheory.EvenTheta.MulLat


