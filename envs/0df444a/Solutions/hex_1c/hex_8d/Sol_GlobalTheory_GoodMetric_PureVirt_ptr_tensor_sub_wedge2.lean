-- Prove2me | solution 1 for GlobalTheory.GoodMetric.PureVirt.ptr_tensor_sub_wedge2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:29.501909+00:00
-- url     : https://prove2.me/submissions/51b40f01-376b-4ceb-ba9e-20b6320b7cdb

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_b3.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AevalDualModel
import Definitions.hex_d0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieTensorProductStatement
import Definitions.hex_1e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieExteriorSquareStatement
import Definitions.hex_01.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulTraceExteriorSquareDerivationPowStatement
import Definitions.hex_b9.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepCombinationPurePowerTrace
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_07.hex_46.Thm_GlobalTheory_T_polynomialMatrixFamilyRep_lie_exteriorSquare
import Theorems.hex_a3.hex_73.Thm_GlobalTheory_T_polynomialMatrixFamilyRep_lie_tensorProduct
import Theorems.hex_13.hex_35.Thm_GlobalTheory_T_two_mul_trace_exteriorSquareDerivation_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.PureVirt
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {S : Type} [CommRing S] [Algebra ℝ S]
namespace GlobalTheory.GoodMetric.PureVirt
theorem _root_.solution (ρ : PolyRep m) (A : Mat m S) (b : ℕ) :
    (ρ.tensor ρ).ptr b A - 2 * ρ.wedge2.ptr b A = 2 ^ b * ρ.ptr b A := by
  have h := GlobalTheory.T.two_mul_trace_exteriorSquareDerivation_pow (ρ.lie A) b
  have e1 : (ρ.tensor ρ).ptr b A = ((kron (ρ.lie A) 1 + kron 1 (ρ.lie A)) ^ b).trace :=
    congrArg (fun L => (L ^ b).trace) (GlobalTheory.T.polynomialMatrixFamilyRep_lie_tensorProduct ρ ρ A)
  have e2 : ρ.wedge2.ptr b A = ((wedge2Lie (ρ.lie A)) ^ b).trace :=
    congrArg (fun L => (L ^ b).trace) (GlobalTheory.T.polynomialMatrixFamilyRep_lie_exteriorSquare ρ A)
  have e3 : ρ.ptr b A = ((ρ.lie A) ^ b).trace := rfl
  linear_combination e1 - 2 * e2 - h - 2 ^ b * e3
end GlobalTheory.GoodMetric.PureVirt
