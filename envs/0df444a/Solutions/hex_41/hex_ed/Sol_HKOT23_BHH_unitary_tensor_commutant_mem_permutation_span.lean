-- Prove2me | solution 1 for HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:11:23.231134+00:00
-- url     : https://prove2.me/submissions/e792bb42-ad26-4f84-a6b3-b056ba0fc2e4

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
import Theorems.hex_33.hex_15.Thm_HKOT23_BHH_matrix_tensor_commutant_mem_permutation_span
import Theorems.hex_f3.hex_73.Thm_HKOT23_BHH_unitary_tensor_commutes_all_matrices
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem solution {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,tensorPower U.val r*T=T*tensorPower U.val r) :
    T ∈ Submodule.span ℂ (Set.range (IncoherentPurity.Adaptive.permutationOp d r)) := by
  exact HKOT23.BHH.matrix_tensor_commutant_mem_permutation_span T (HKOT23.BHH.unitary_tensor_commutes_all_matrices T hT)
