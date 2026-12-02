-- Prove2me | Definitions.hex_72.hex_ae.Def_HKOT23Verified_HKOT23UniformLawProbability
-- name    : HKOT23Verified_HKOT23UniformLawProbability
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:25.825585+00:00
-- url     : https://prove2.me/theorems/72aefb81-e759-505d-9cf1-19de68806b18
-- statement:
--   For each dimension $d\in\mathbb N$, this bundle gives the source unitary type $U(d)$ its measurable structure as a subtype of the complex $d\times d$ matrices.
--
--   The supplied content is the local measurable-space instance used in the proof that the uniform-POVM outcome law is a probability measure. The bundle introduces no new uniform law, and the probability theorem is a separate verified node.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23UniformLawProbability.lean, lines 11–12 (source module Solutions.HKOT23UniformLawProbability). GKKT20, as cited in HKOT23 Section 2.1, https://arxiv.org/pdf/2302.14066v2, uniform-POVM outcome law.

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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis uniformLaw)

noncomputable local instance uniformProbabilityMeasurable (d : ℕ) :
    MeasurableSpace (IncoherentPurity.Adaptive.Unitary d) := Subtype.instMeasurableSpace



end HKOT23.GKKT

end


