-- Prove2me | solution 1 for HKOT23.BHH.permutation_tensorPower_commute
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:31.466057+00:00
-- url     : https://prove2.me/submissions/76ed3d1f-f1bf-4908-b80b-ad6149f04b44

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)

theorem solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (r : ℕ) (π : Equiv.Perm (Fin r)) :
    permutationOp d r π*tensorPower A r=tensorPower A r*permutationOp d r π := by
  classical
  ext i j
  have he (q : Fin r → Fin d) : i=q ∘ π.symm ↔ q=i ∘ π := by
    constructor
    · intro h
      funext a
      simpa only [Function.comp_apply,π.symm_apply_apply] using (congrFun h (π a)).symm
    · intro h
      funext a
      simpa only [Function.comp_apply,π.apply_symm_apply] using (congrFun h (π.symm a)).symm
  simp only [Matrix.mul_apply,permutationOp,he,ite_mul,mul_ite,zero_mul,mul_zero,
    one_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true,tensorPower,Function.comp_apply]
  simpa only [π.apply_symm_apply] using
    (Equiv.prod_comp π.symm (fun a => A (i (π a)) (j a))).symm
