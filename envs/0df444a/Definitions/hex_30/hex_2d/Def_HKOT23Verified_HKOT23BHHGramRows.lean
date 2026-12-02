-- Prove2me | Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
-- name    : HKOT23Verified_HKOT23BHHGramRows
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:47:03.500387+00:00
-- url     : https://prove2.me/theorems/302dfa93-0693-5eb5-b6a1-538ea163cf3b
-- statement:
--   For $d,r\in\mathbb N$ and $\pi\in S_r$, let $P_\pi$ act on the basis words $\operatorname{Fin}(r)\to\operatorname{Fin}(d)$ by permutation of tensor positions. Define
--   $$v_\pi=(\sqrt{d^r})^{-1}\operatorname{vec}(P_\pi)\in\mathbb C^{(\operatorname{Fin}(r)\to\operatorname{Fin}(d))^2}.$$
--   The coordinate pair records the matrix row first and the matrix column second. Lean's total inverse is used, so an inverse of zero is zero; unit-vector conclusions require the separate positive-dimension hypotheses.
--
--   These vectors are the columns of the BHH permutation frames and the inputs to their overlap and Gram estimates.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHGramRows.lean, lines 11–14 (source module Solutions.HKOT23BHHGramRows). BHH16, https://arxiv.org/pdf/1208.0692v4, normalized permutation vectors in (54)–(59); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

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
open scoped ComplexOrder

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)

noncomputable def permutationVector (d r : ℕ) (π : Equiv.Perm (Fin r)) :
    EuclideanSpace ℂ ((Fin r → Fin d) × (Fin r → Fin d)) :=
  (((Real.sqrt ((d:ℝ)^r))⁻¹:ℝ):ℂ) •
    WithLp.toLp 2 (fun z => permutationOp d r π z.1 z.2)

















end HKOT23.BHH

end


