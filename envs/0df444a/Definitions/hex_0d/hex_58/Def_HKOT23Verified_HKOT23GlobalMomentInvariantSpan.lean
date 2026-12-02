-- Prove2me | Definitions.hex_0d.hex_58.Def_HKOT23Verified_HKOT23GlobalMomentInvariantSpan
-- name    : HKOT23Verified_HKOT23GlobalMomentInvariantSpan
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:49:45.834755+00:00
-- url     : https://prove2.me/theorems/0d58eca0-92a0-594d-b95d-ada74d24a665
-- statement:
--   For dimension $d$ and order $r=k+1$, define the complex linear map sending a matrix on length-$r$ basis words to its vectorization in the paired moment coordinate space. Linearity allows spans and commutant membership to be transported through vectorization.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23GlobalMomentInvariantSpan.lean. https://arxiv.org/pdf/1208.0692v4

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

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)

noncomputable def momentVectorizationLinear (d k : ℕ) :
    Matrix (Fin (k+1) → Fin d) (Fin (k+1) → Fin d) ℂ →ₗ[ℂ]
      (HKOT23.MomentIndex d k → ℂ) where
  toFun M := (momentVectorization d k M).ofLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl



end HKOT23.BHH

end


