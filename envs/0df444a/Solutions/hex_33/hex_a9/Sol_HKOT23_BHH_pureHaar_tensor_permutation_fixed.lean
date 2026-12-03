-- Prove2me | solution 1 for HKOT23.BHH.pureHaar_tensor_permutation_fixed
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:48.621812+00:00
-- url     : https://prove2.me/submissions/03888c88-7019-43aa-86d5-d0b480ca175a

import Definitions.hex_5f.hex_33.Def_HKOT23Verified_HKOT23HaarSymmetricNormalizer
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_70.hex_2b.Thm_HKOT23_BHH_permutation_mul_matrix
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)









theorem permutation_pure_tensor_fixed {d r : ℕ} (v : Fin d → ℂ) (π : Equiv.Perm (Fin r)) :
    permutationOp d r π*tensorPower (outer v) r=tensorPower (outer v) r := by
  classical
  ext i j
  rw [permutation_mul_matrix]
  simp only [tensorPower,outer,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,
    Function.comp_apply,Finset.prod_mul_distrib]
  rw [Equiv.prod_comp π (fun a => v (i a))]





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (π : Equiv.Perm (Fin r)) :
    permutationOp d r π*HKOT23.BHH.pureHaarTensorMatrix H r=HKOT23.BHH.pureHaarTensorMatrix H r := by
  classical
  ext i j
  rw [HKOT23.BHH.permutation_mul_matrix]
  change (∫ v,tensorPower (outer v) r (i ∘ π) j ∂pureHaar H)=
    (∫ v,tensorPower (outer v) r i j ∂pureHaar H)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  have hh := congrArg (fun A : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ => A i j)
    (HKOT23.BHH.permutation_pure_tensor_fixed v π)
  simpa only [HKOT23.BHH.permutation_mul_matrix] using hh
