-- Prove2me | solution 1 for HKOT23.BHH.overlapResidual_eq_projector_products
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:58.835553+00:00
-- url     : https://prove2.me/submissions/35ff8393-9a6e-482b-af8c-ac7ff596c871

import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)



theorem tensorVector_inner {I : Type*} [Fintype I]
    (v w : EuclideanSpace ℂ I) (n : ℕ) :
    inner ℂ (tensorVector v n) (tensorVector w n)=(inner ℂ v w)^n := by
  classical
  change (∑ x : Fin n → I,(∏ j,w.ofLp (x j))*star (∏ j,v.ofLp (x j)))=
    (∑ x : I,w.ofLp x*star (v.ofLp x))^n
  simp_rw [star_prod,← Finset.prod_mul_distrib]
  exact (Fintype.sum_pow (fun a => w.ofLp a*star (v.ofLp a)) n).symm









end HKOT23.BHH

end
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace

theorem solution {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) (ell : ℕ) (i : J) :
    HKOT23.BHH.overlapResidual v ell i=
      ∑ j ∈ Finset.univ.erase i,TensorProduct.mapL
        (rankOne ℂ (HKOT23.BHH.tensorVector (v j) ell) (HKOT23.BHH.tensorVector (v j) ell)*
          rankOne ℂ (HKOT23.BHH.tensorVector (v i) ell) (HKOT23.BHH.tensorVector (v i) ell))
        (rankOne ℂ (v j) (v j)*(1-rankOne ℂ (v i) (v i))) := by
  classical
  unfold HKOT23.BHH.overlapResidual
  apply Finset.sum_congr rfl
  intro j _
  have hprod : rankOne ℂ (HKOT23.BHH.tensorVector (v j) ell) (HKOT23.BHH.tensorVector (v j) ell)*
      rankOne ℂ (HKOT23.BHH.tensorVector (v i) ell) (HKOT23.BHH.tensorVector (v i) ell)=
        (inner ℂ (HKOT23.BHH.tensorVector (v j) ell) (HKOT23.BHH.tensorVector (v i) ell)) •
          rankOne ℂ (HKOT23.BHH.tensorVector (v j) ell) (HKOT23.BHH.tensorVector (v i) ell) := by
    apply ContinuousLinearMap.ext
    intro x
    change inner ℂ (HKOT23.BHH.tensorVector (v j) ell)
      (inner ℂ (HKOT23.BHH.tensorVector (v i) ell) x • HKOT23.BHH.tensorVector (v i) ell) • HKOT23.BHH.tensorVector (v j) ell=_
    simp only [inner_smul_right,ContinuousLinearMap.smul_apply,rankOne_apply,smul_smul,mul_comm]
  rw [hprod,HKOT23.BHH.tensorVector_inner,TensorProduct.mapL_smul_left]
