-- Prove2me | Definitions.hex_d1.hex_e7.Def_HKOT23Verified_HKOT23HaarColumns
-- name    : HKOT23Verified_HKOT23HaarColumns
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:24.784776+00:00
-- url     : https://prove2.me/theorems/d1e7d8b3-590a-597d-b64c-533e407d93fa
-- statement:
--   For each $d\in\mathbb N$, this bundle supplies the subtype measurable-space instance for the source unitary type $U(d)$ inside the complex $d\times d$ matrices.
--
--   This is the measure-theoretic context used to compare the distributions of different Haar-unitary columns with the first-column pure-Haar law. The bundle itself contains only the local instance, while equality of the column laws is a separate theorem.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23HaarColumns.lean, lines 10–11 (source module Solutions.HKOT23HaarColumns). GKKT20, as cited in HKOT23 Section 2.1, https://arxiv.org/pdf/2302.14066v2, uniform-POVM moment analysis.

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
open MeasureTheory

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)

noncomputable local instance haarColumnsSourceMeasurable (d : ℕ) :
    MeasurableSpace (IncoherentPurity.Adaptive.Unitary d) := Subtype.instMeasurableSpace





end HKOT23.GKKT

end


