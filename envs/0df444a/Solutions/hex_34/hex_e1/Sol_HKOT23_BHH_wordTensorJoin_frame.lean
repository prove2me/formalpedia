-- Prove2me | solution 1 for HKOT23.BHH.wordTensorJoin_frame
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:18.357553+00:00
-- url     : https://prove2.me/submissions/97d95731-8fe8-4d9e-a8fd-8e0060e141d6

import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_e4.hex_97.Def_HKOT23Verified_HKOT23TensorFrameTransport
import Definitions.hex_b0.hex_c7.Def_HKOT23Verified_HKOT23WordTensorCoordinates
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_af.hex_2a.Thm_HKOT23_BHH_wordTensorJoin_tensorVector
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.BHH.frameWordTensorNorm
attribute [local instance] HKOT23.BHH.frameWordTensorInner
attribute [local instance] HKOT23.BHH.frameWordTensorComplete
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace HKOT23.BHH
open InnerProductSpace







theorem isometry_conj_rankOne {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (v w : E) :
    e.conjStarAlgEquiv (rankOne ℂ v w)=rankOne ℂ (e v) (e w) := by
  ext x
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,rankOne_apply,map_smul]
  have hi : inner ℂ w (e.symm x)=inner ℂ (e w) x := by
    simpa only [e.apply_symm_apply] using (e.inner_map_map w (e.symm x)).symm
  rw [hi]

theorem tensor_mapL_rankOne {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (v w : E) (x y : F) :
    TensorProduct.mapL (rankOne ℂ v w) (rankOne ℂ x y)=
      rankOne ℂ (v ⊗ₜ[ℂ] x) (w ⊗ₜ[ℂ] y) := by
  apply ContinuousLinearMap.coe_injective
  apply TensorProduct.ext'
  intro a b
  change TensorProduct.mapL (rankOne ℂ v w) (rankOne ℂ x y) (a ⊗ₜ[ℂ] b)=
    rankOne ℂ (v ⊗ₜ[ℂ] x) (w ⊗ₜ[ℂ] y) (a ⊗ₜ[ℂ] b)
  simp only [TensorProduct.mapL_tmul,rankOne_apply,TensorProduct.inner_tmul,
    TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,mul_comm]









end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace
attribute [local instance] HKOT23.BHH.frameWordTensorNorm
attribute [local instance] HKOT23.BHH.frameWordTensorInner
attribute [local instance] HKOT23.BHH.frameWordTensorComplete

theorem solution {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (v : J → EuclideanSpace ℂ I) (n m : ℕ) :
    (HKOT23.BHH.wordTensorJoin n m).conjStarAlgEquiv
      (∑ j,TensorProduct.mapL
        (rankOne ℂ (HKOT23.BHH.tensorVector (v j) n) (HKOT23.BHH.tensorVector (v j) n))
        (rankOne ℂ (HKOT23.BHH.tensorVector (v j) m) (HKOT23.BHH.tensorVector (v j) m)))=
      ∑ j,rankOne ℂ (HKOT23.BHH.tensorVector (v j) (n+m)) (HKOT23.BHH.tensorVector (v j) (n+m)) := by
  simp only [map_sum,HKOT23.BHH.tensor_mapL_rankOne,HKOT23.BHH.isometry_conj_rankOne,HKOT23.BHH.wordTensorJoin_tensorVector]
