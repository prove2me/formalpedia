-- Prove2me | Definitions.hex_6a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLatticeQuotIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLatticeQuotIdeal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:49:14.875056+00:00
-- url     : https://prove2.me/theorems/6a6fd23d-fb9d-5772-b8bb-30e1339c1d2d
-- title:
--   Card Lattice Quot Ideal
-- statement:
--   Definitions and structural lemmas for Card Lattice Quot Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardLatticeQuotIdeal.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f6.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_PolarLatticePairs
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Definitions.hex_2c.hex_b8.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_AbsNormEqRelIndexMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs
open scoped Pointwise
noncomputable section
namespace GlobalTheory.MatrixLatticeIndex
end GlobalTheory.MatrixLatticeIndex


