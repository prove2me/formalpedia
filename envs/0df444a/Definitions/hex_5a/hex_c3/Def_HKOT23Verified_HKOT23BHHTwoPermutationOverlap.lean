-- Prove2me | Definitions.hex_5a.hex_c3.Def_HKOT23Verified_HKOT23BHHTwoPermutationOverlap
-- name    : HKOT23Verified_HKOT23BHHTwoPermutationOverlap
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:47:02.129192+00:00
-- url     : https://prove2.me/theorems/5ac39dce-3872-503a-aa45-6deb497282b1
-- statement:
--   For a dimension $d\in\mathbb N$, define the explicit equivalence
--   $$(\operatorname{Fin}(2)\to\operatorname{Fin}(d))\simeq\operatorname{Fin}(d)\times\operatorname{Fin}(d),\qquad f\mapsto(f(0),f(1)).$$
--   Its inverse sends $(a,b)$ to the two-entry word $[a,b]$.
--
--   This coordinate conversion is used to express the two-permutation overlap in ordinary ordered-pair coordinates. The bundle contains this equivalence; the overlap calculation is proved separately.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHTwoPermutationOverlap.lean, lines 9–13 (source module Solutions.HKOT23BHHTwoPermutationOverlap). BHH16, https://arxiv.org/pdf/1208.0692v4, two-permutation specialization of the permutation-frame analysis; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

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
open IncoherentPurity.Adaptive (permutationOp)

def twoWordEquiv (d : ℕ) : (Fin 2 → Fin d) ≃ (Fin d × Fin d) where
  toFun f := (f 0,f 1)
  invFun p := ![p.1,p.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := rfl







end HKOT23.BHH

end


