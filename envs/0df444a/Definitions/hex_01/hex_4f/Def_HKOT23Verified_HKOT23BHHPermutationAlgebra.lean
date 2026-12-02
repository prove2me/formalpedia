-- Prove2me | Definitions.hex_01.hex_4f.Def_HKOT23Verified_HKOT23BHHPermutationAlgebra
-- name    : HKOT23Verified_HKOT23BHHPermutationAlgebra
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:43.108151+00:00
-- url     : https://prove2.me/theorems/014f8820-2549-5b45-9f94-7b3396a36238
-- statement:
--   For $d,r\in\mathbb N$ and $\pi,\sigma\in S_r$, the tensor-permutation matrices on the $d^r$ basis words satisfy
--   $$P_1=I,\qquad P_{\pi\sigma}=P_\pi P_\sigma.$$
--   The underlying convention sends a word $x$ to $x\circ\pi^{-1}$.
--
--   This bundle contains the proved identity and multiplication lemmas needed to construct the tensor-permutation group homomorphism. It introduces no additional permutation-matrix definition.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHPermutationAlgebra.lean, lines 10–23 (source module Solutions.HKOT23BHHPermutationAlgebra). BHH16, https://arxiv.org/pdf/1208.0692v4, tensor-permutation representation in the Schur–Weyl ground-space argument; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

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
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)

theorem permutationOp_one (d r : ℕ) : permutationOp d r 1=1 := by
  classical
  ext i j
  simp only [permutationOp,show j ∘ (1:Equiv.Perm (Fin r)).symm=j from rfl,Matrix.one_apply]

theorem permutationOp_mul (d r : ℕ) (π σ : Equiv.Perm (Fin r)) :
    permutationOp d r (π*σ)=permutationOp d r π*permutationOp d r σ := by
  classical
  ext i j
  simp only [permutationOp,Matrix.mul_apply]
  have he : j ∘ (π*σ).symm=(j ∘ σ.symm) ∘ π.symm := by
    funext q
    rfl
  simp only [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]







end HKOT23.BHH

end


