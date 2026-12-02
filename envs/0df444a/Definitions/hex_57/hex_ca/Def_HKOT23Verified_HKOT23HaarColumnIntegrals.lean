-- Prove2me | Definitions.hex_57.hex_ca.Def_HKOT23Verified_HKOT23HaarColumnIntegrals
-- name    : HKOT23Verified_HKOT23HaarColumnIntegrals
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:22.106177+00:00
-- url     : https://prove2.me/theorems/57ca88ce-0cc1-5b51-8014-0a75ecebe22c
-- statement:
--   For every $d\in\mathbb N$, equip the source unitary type $U(d)$ with the measurable-space structure inherited from its ambient complex matrix space.
--
--   This bundle contains the local instance needed to formulate integrals of unitary columns and their Born-weighted sums in the GKKT uniform-POVM analysis. It defines no new integral or distribution; the column-integral identities are separate verified theorems.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23HaarColumnIntegrals.lean, lines 11–12 (source module Solutions.HKOT23HaarColumnIntegrals). GKKT20, as cited in HKOT23 Section 2.1, https://arxiv.org/pdf/2302.14066v2, uniform-POVM moment analysis.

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
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)

noncomputable local instance haarColumnIntegralSourceMeasurable (d : ℕ) :
    MeasurableSpace (IncoherentPurity.Adaptive.Unitary d) := Subtype.instMeasurableSpace





end HKOT23.GKKT

end


