-- Prove2me | Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSmoothEigenvectorCasimirDifferenceOperator
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSmoothEigenvectorCasimirDifferenceOperator
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:11:27.880786+00:00
-- url     : https://prove2.me/theorems/8ccce96e-9fa8-5df3-a5e1-710b578fee63
-- title:
--   Exists Smooth Eigenvector Casimir Difference Operator
-- statement:
--   Definitions and structural lemmas for Exists Smooth Eigenvector Casimir Difference Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsSmoothEigenvectorCasimirDifferenceOperator.lean

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerKAvgNeZero
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis
  GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
namespace GlobalTheory.TypeSum.CasBasis
end GlobalTheory.TypeSum.CasBasis
end


