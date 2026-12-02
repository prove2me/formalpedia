-- Prove2me | Definitions.hex_10.hex_dc.Def_HKOT23Verified_HKOT23HaarMomentInvariance
-- name    : HKOT23Verified_HKOT23HaarMomentInvariance
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:42:31.331463+00:00
-- url     : https://prove2.me/theorems/10dcdd0a-5b4d-597f-8043-42a3b64f867b
-- statement:
--   For each dimension, provide the measurable structure on the source unitary type used in the invariant Haar-moment construction. The bundle fixes the underlying measure space needed by the separately proved translation-invariance and fixed-vector results.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23HaarMomentInvariance.lean. https://arxiv.org/pdf/1208.0692v4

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

noncomputable local instance momentInvariantSourceMeasurable (d : ℕ) :
    MeasurableSpace (IncoherentPurity.Adaptive.Unitary d) := Subtype.instMeasurableSpace











end HKOT23.BHH

end


