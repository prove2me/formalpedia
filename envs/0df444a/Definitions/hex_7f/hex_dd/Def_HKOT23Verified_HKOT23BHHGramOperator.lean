-- Prove2me | Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
-- name    : HKOT23Verified_HKOT23BHHGramOperator
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:49:32.964665+00:00
-- url     : https://prove2.me/theorems/7fdd9f04-379b-5232-908f-5b6b6da1e791
-- statement:
--   For $d,r\in\mathbb N$, let $v_\pi$ be the normalized vectorization of the tensor-permutation operator $P_\pi$ on $(\mathbb C^d)^{\otimes r}$. Define the $r!\times r!$ matrix
--   $$G_{d,r}(\sigma,\pi)=\langle v_\sigma,v_\pi\rangle,\qquad\sigma,\pi\in S_r.$$
--   The complex inner product is conjugate-linear in its first argument.
--
--   This bundle supplies the Gram matrix used to turn permutation-vector row estimates into bounds for the frame operator.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHGramOperator.lean, lines 11–13 (source module Solutions.HKOT23BHHGramOperator). BHH16, https://arxiv.org/pdf/1208.0692v4, permutation-frame estimates (54)–(55); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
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
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis)

noncomputable def permutationGramMatrix (d r : ℕ) :
    Matrix (Equiv.Perm (Fin r)) (Equiv.Perm (Fin r)) ℂ :=
  fun σ π => inner ℂ (permutationVector d r σ) (permutationVector d r π)





end HKOT23.BHH

end


