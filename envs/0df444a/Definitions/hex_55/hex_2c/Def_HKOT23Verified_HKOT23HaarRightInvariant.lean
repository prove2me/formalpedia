-- Prove2me | Definitions.hex_55.hex_2c.Def_HKOT23Verified_HKOT23HaarRightInvariant
-- name    : HKOT23Verified_HKOT23HaarRightInvariant
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:42:27.388987+00:00
-- url     : https://prove2.me/theorems/552c4a22-513b-5a99-b622-b50e5cadc792
-- statement:
--   For each dimension $d$, this bundle equips the source unitary type with its measurable structure. It supplies the common measure-theoretic setting in which right translations and Haar integration are compared; the right-invariance theorem is a separate verified node.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23HaarRightInvariant.lean. https://arxiv.org/pdf/1208.0692v4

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
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TopologicalSpace

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis)

noncomputable local instance haarRightSourceMeasurable (d : ℕ) :
    MeasurableSpace (IncoherentPurity.Adaptive.Unitary d) := Subtype.instMeasurableSpace



end HKOT23.GKKT

end


