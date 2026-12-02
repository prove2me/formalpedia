-- Prove2me | Definitions.hex_f6.hex_bf.Def_HKOT23Verified_HKOT23BHHTracePermutationSum
-- name    : HKOT23Verified_HKOT23BHHTracePermutationSum
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:39.566723+00:00
-- url     : https://prove2.me/theorems/f6bf6ecd-1e77-5996-b875-f146d9af8f29
-- statement:
--   For each $d\in\mathbb N$, this bundle equips the source unitary type $U(d)$, a subtype of the complex $d\times d$ matrices, with the measurable space induced from the ambient matrix space.
--
--   The supplied item is a local measurable-space instance used by the Haar-integral proof of the trace-permutation identity. The trace identity and its estimates are published as separate theorem nodes; no new trace-sum definition is introduced here.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHTracePermutationSum.lean, lines 12–13 (source module Solutions.HKOT23BHHTracePermutationSum). BHH16, https://arxiv.org/pdf/1208.0692v4, Haar/permutation moment normalization; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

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
open MeasureTheory

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)

noncomputable local instance tracePermutationSourceMeasurable (d : ℕ) :
    MeasurableSpace (IncoherentPurity.Adaptive.Unitary d) := Subtype.instMeasurableSpace





end HKOT23.BHH

end


