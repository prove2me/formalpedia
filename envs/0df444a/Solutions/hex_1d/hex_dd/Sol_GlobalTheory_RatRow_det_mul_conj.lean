-- Prove2me | solution 1 for GlobalTheory.RatRow.det_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:37:27.510183+00:00
-- url     : https://prove2.me/submissions/95874513-ef9b-4c74-8add-af639dde102e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_be.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDvdMulInvolutionAddOne
import Definitions.hex_3c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetRationalMatrixTwoSidedMulEqProdEmbeddingsStatement
import Definitions.hex_8b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalMatrixMulThetaLatticesStatement
import Definitions.hex_ce.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryThetaConstantEqInverseDeterminantPhaseStatement
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackFirstGroupRationalPointEqSmul
import Theorems.hex_ff.hex_a5.Thm_GlobalTheory_RatRow_det_adj
import Theorems.hex_c6.hex_7e.Thm_GlobalTheory_RatRow_adj_one_sub
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.RatRow
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.RatRow
theorem _root_.solution (hN : Even N) {γ : Matrix (Fin N) (Fin N) D.host.E} (h : γ * adj D γ = 1) :
    γ.det * D.host.conj (1 - γ).det = (1 - γ).det := by
  rw [← det_adj, adj_one_sub, ← Matrix.det_mul, Matrix.mul_sub, h, Matrix.mul_one, ← neg_sub, Matrix.det_neg,
    Fintype.card_fin, hN.neg_one_pow, one_mul]
end GlobalTheory.RatRow
