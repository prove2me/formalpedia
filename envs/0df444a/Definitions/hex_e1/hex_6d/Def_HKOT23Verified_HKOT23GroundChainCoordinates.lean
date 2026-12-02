-- Prove2me | Definitions.hex_e1.hex_6d.Def_HKOT23Verified_HKOT23GroundChainCoordinates
-- name    : HKOT23Verified_HKOT23GroundChainCoordinates
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:07.619479+00:00
-- url     : https://prove2.me/theorems/e16d24c0-5904-5b7f-82f8-4ddf0c06e963
-- statement:
--   For local dimension $d$, chain length $n$, and tensor order $r=k+1$, choose a bijection from the $d^n$ global basis indices to words of length $n$ over a $d$-symbol alphabet. This induces a bijection from paired global moment indices to length-$n$ words of pairs of length-$r$ local words. The basis bijection in this bundle is chosen by cardinality. Compatibility with the actual circuit wire order is supplied separately by the physical-basis coordinate construction.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23GroundChainCoordinates.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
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
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator

namespace HKOT23.BHH

noncomputable def momentChainEquiv (d k n : ℕ) :
    HKOT23.MomentIndex (d^n) k ≃
      (Fin n → ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin d))) :=
  (momentPairEquiv (d^n) k).trans
    (chainWordPairEquiv d (k+1) n (chainDimensionEquiv d n)).symm









end HKOT23.BHH

end


