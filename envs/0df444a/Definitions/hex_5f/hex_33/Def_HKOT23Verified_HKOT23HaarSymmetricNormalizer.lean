-- Prove2me | Definitions.hex_5f.hex_33.Def_HKOT23Verified_HKOT23HaarSymmetricNormalizer
-- name    : HKOT23Verified_HKOT23HaarSymmetricNormalizer
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:47:18.492818+00:00
-- url     : https://prove2.me/theorems/5f3392c2-f56d-51ec-b8cb-41a8cc08e2fc
-- statement:
--   For a Haar-basis law $H$ in dimension $d$ and $r\in\mathbb N$, define the $d^r\times d^r$ matrix, with rows and columns indexed by words $\operatorname{Fin}(r)\to\operatorname{Fin}(d)$, by the entrywise integral
--   $$T_{H,r}(i,j)=\int\bigl((|v\rangle\langle v|)^{\otimes r}\bigr)_{i,j}\,d\operatorname{pureHaar}_H(v).$$
--   Here $\operatorname{pureHaar}_H$ is the source pure-state law and $|v\rangle\langle v|$ is its rank-one outer product.
--
--   This bundle defines the matrix to which the symmetric-subspace normalization and permutation identities apply. It does not itself assert the normalization formula.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23HaarSymmetricNormalizer.lean, lines 36–38 (source module Solutions.HKOT23HaarSymmetricNormalizer). BHH16, https://arxiv.org/pdf/1208.0692v4, symmetric-subspace Haar-moment normalization; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)



noncomputable def pureHaarTensorMatrix {d : ℕ} (H : HaarBasis d) (r : ℕ) :
    Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ :=
  Matrix.of fun i j => ∫ v,tensorPower (outer v) r i j ∂pureHaar H











end HKOT23.BHH

end


