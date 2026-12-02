-- Prove2me | Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
-- name    : HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:29.903159+00:00
-- url     : https://prove2.me/theorems/08e08886-0c01-5727-a6fa-7b96e919833f
-- statement:
--   For local dimension $d$, tensor order $r$, and chain length $n$, let $v_\pi\in\mathbb C^{(\operatorname{Fin}(r)\to\operatorname{Fin}(d))^2}$ be the normalized vectorization of the tensor-permutation operator indexed by $\pi\in S_r$. Define the frame-column matrix and frame operator by
--   $$V_n(x,\pi)=(v_\pi^{\otimes n})_x,\qquad X_n=V_nV_n^*,$$
--   and define the permutation-chain span projection as the spectral support of the positive matrix $X_n$. Its rows are indexed by length-$n$ words of pairs of length-$r$ local words, and its columns by $S_r$.
--
--   The bundle also chooses a cardinality equivalence $\operatorname{Fin}(d^n)\simeq(\operatorname{Fin}(n)\to\operatorname{Fin}(d))$. These are the chain-frame objects on which quasi-orthogonality estimates are stated.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHChainQuasiOrthogonality.lean, lines 10–22 (source module Solutions.HKOT23BHHChainQuasiOrthogonality). BHH16, https://arxiv.org/pdf/1208.0692v4, permutation-frame estimates (54)–(59); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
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
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis)

noncomputable def chainDimensionEquiv (d n : ℕ) : Fin (d^n) ≃ (Fin n → Fin d) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Fin d)=d^n)).symm

noncomputable def permutationChainFrameMatrix (d r n : ℕ) :
    Matrix (Fin n → ((Fin r → Fin d) × (Fin r → Fin d))) (Equiv.Perm (Fin r)) ℂ :=
  fun x π => (tensorVector (permutationVector d r π) n).ofLp x

noncomputable def permutationChainFrame (d r n : ℕ) :=
  permutationChainFrameMatrix d r n*(permutationChainFrameMatrix d r n).conjTranspose

noncomputable def permutationChainSpanProjection (d r n : ℕ) :=
  spectralSupport (permutationChainFrame d r n)
    (Matrix.posSemidef_self_mul_conjTranspose (permutationChainFrameMatrix d r n)).isHermitian









end HKOT23.BHH

end


