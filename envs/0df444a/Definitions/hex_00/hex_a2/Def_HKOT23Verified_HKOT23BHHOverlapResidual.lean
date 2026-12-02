-- Prove2me | Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
-- name    : HKOT23Verified_HKOT23BHHOverlapResidual
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:49:32.264+00:00
-- url     : https://prove2.me/theorems/00a25c80-468e-5ffb-849d-b151e2438f2c
-- statement:
--   Let $I,J$ be finite index sets, $v_j\in\mathbb C^I$, $\ell\in\mathbb N$, and $i\in J$. Write $v_j^{[\ell]}$ for the coefficient tensor power, and let $|a\rangle\langle b|$ denote $z\mapsto\langle b,z\rangle a$. On $\mathbb C^{I^\ell}\otimes\mathbb C^I$, define
--   $$\mathcal R_i=\sum_{j\ne i}\langle v_j,v_i\rangle^\ell\,\bigl|v_j^{[\ell]}\bigr\rangle\bigl\langle v_i^{[\ell]}\bigr|\otimes\Bigl(|v_j\rangle\langle v_j|\,(I-|v_i\rangle\langle v_i|)\Bigr).$$
--   The inner product is conjugate-linear in the first argument, and operator products compose from right to left.
--
--   This is the residual obtained from the first line of BHH16 (74), with the bra/ket order fixed by actual rank-one multiplication. Its displayed coefficient has power $\ell$; the definition does not replace it by a $2\ell$ power.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHOverlapResidual.lean, lines 30–39 (source module Solutions.HKOT23BHHOverlapResidual). BHH16, https://arxiv.org/pdf/1208.0692v4, first line of (74), with the direct-power convention checked locally; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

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
open scoped TensorProduct

namespace HKOT23.BHH
open InnerProductSpace





/-- BHH16 (74), using the tensor-vector coefficient model of the first
ell copies. This expression is obtained from the first line of (74),
with the bra/ket order determined by multiplication of rank-one maps. -/
noncomputable def overlapResidual {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) (ell : ℕ) (i : J) :
    (EuclideanSpace ℂ (Fin ell → I) ⊗[ℂ] EuclideanSpace ℂ I) →L[ℂ]
      (EuclideanSpace ℂ (Fin ell → I) ⊗[ℂ] EuclideanSpace ℂ I) :=
  ∑ j ∈ Finset.univ.erase i,(inner ℂ (v j) (v i))^ell •
    TensorProduct.mapL (rankOne ℂ (tensorVector (v j) ell) (tensorVector (v i) ell))
      (rankOne ℂ (v j) (v j)*(1-rankOne ℂ (v i) (v i)))







end HKOT23.BHH

end


