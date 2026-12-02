-- Prove2me | Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
-- name    : HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:28.77616+00:00
-- url     : https://prove2.me/theorems/9293ecc7-3a46-5877-9348-a23eb5fa474a
-- statement:
--   For dimension $d$ and $r=k+1$, reindex each normalized permutation vector $v_\pi$ into the paired moment index set $\mathcal M_{d,k}$ using the explicit equivalence between $\mathcal M_{d,k}$ and pairs of length-$r$ basis words. Define
--   $$V(x,\pi)=v_\pi(\operatorname{momentPairEquiv}(x)),\qquad X=VV^*,\qquad P=\operatorname{supp}(X).$$
--   Here $V$ has rows indexed by $\mathcal M_{d,k}$ and columns indexed by $S_{k+1}$, and the support is defined spectrally from the positive frame matrix.
--
--   These definitions place the permutation frame and its span projection in the exact coordinate space of the HKOT23 moment operator. Quantitative quasi-orthogonality is a separate result.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHMomentQuasiOrthogonality.lean, lines 11–44 (source module Solutions.HKOT23BHHMomentQuasiOrthogonality). BHH16, https://arxiv.org/pdf/1208.0692v4, permutation-frame estimates (54)–(59); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2, paired moment representation.

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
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
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

/-- Normalized permutation vectors in the actual C.1 moment indices. -/
noncomputable def permutationMomentVector (d k : ℕ) (π : Equiv.Perm (Fin (k+1))) :
    EuclideanSpace ℂ (HKOT23.MomentIndex d k) :=
  WithLp.toLp 2 (fun x => (permutationVector d (k+1) π).ofLp (momentPairEquiv d k x))





noncomputable def permutationMomentFrameMatrix (d k : ℕ) :
    Matrix (HKOT23.MomentIndex d k) (Equiv.Perm (Fin (k+1))) ℂ :=
  fun x π => (permutationMomentVector d k π).ofLp x

noncomputable def permutationMomentFrame (d k : ℕ) :=
  permutationMomentFrameMatrix d k*(permutationMomentFrameMatrix d k).conjTranspose

noncomputable def permutationMomentProjection (d k : ℕ) :=
  spectralSupport (permutationMomentFrame d k)
    (Matrix.posSemidef_self_mul_conjTranspose (permutationMomentFrameMatrix d k)).isHermitian







end HKOT23.BHH

end


