-- Prove2me | Definitions.hex_43.hex_9a.Def_HKOT23Verified_HKOT23LocalStepLaw
-- name    : HKOT23Verified_HKOT23LocalStepLaw
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:18.382287+00:00
-- url     : https://prove2.me/theorems/439ab955-7ab1-5f58-9cff-87bfee50c93c
-- statement:
--   For a register of $b\ge2$ qubits and an edge $e\in\operatorname{Fin}(b-1)$, the placement map
--   $$\iota_e:U(4)\longrightarrow U(2^b)$$
--   is continuous in the usual finite-dimensional matrix topologies. It embeds the input on wires $(e,e+1)$ and acts as the identity on the remaining wires.
--
--   This bundle contains the proved continuity theorem used to push Haar measure through local placement and to integrate the placed moment representation. It introduces no new local-step probability law.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23LocalStepLaw.lean, lines 17–32 (source module Solutions.HKOT23LocalStepLaw). BHH16, https://arxiv.org/pdf/1208.0692v4, local Haar step in (28)–(29); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_e9.hex_08.Def_HKOT23Verified_HKOT23SparseMomentFeatures
import Definitions.hex_8d.hex_66.Def_HKOT23Verified_Section5CircuitValidity
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
open scoped ENNReal

namespace HKOT23.BHH



theorem localEmbeddedUnitary_continuous {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) :
    Continuous (localEmbeddedUnitary hb edge) := by
  apply Continuous.subtype_mk
  change Continuous (fun U => (localEmbeddedUnitary hb edge U).val)
  simp_rw [localEmbeddedUnitary_val]
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  by_cases h : localRestAgreement hb edge x y
  · have he : Continuous (fun U : Matrix.unitaryGroup (Fin 4) ℂ =>
        U.val (localRestriction hb edge x) (localRestriction hb edge y)) :=
      (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
    simpa only [sparseEntryEmbedding,Matrix.of_apply,if_pos h] using he
  · simpa only [sparseEntryEmbedding,Matrix.of_apply,if_neg h] using
      (continuous_const : Continuous (fun _ : Matrix.unitaryGroup (Fin 4) ℂ => (0:ℂ)))







end HKOT23.BHH

end


