-- Prove2me | solution 1 for HKOT23.BHH.local_haar_moments
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:13:08.758569+00:00
-- url     : https://prove2.me/submissions/830b5d89-1d02-4aae-a7f4-57f0634af0bb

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
import Theorems.hex_53.hex_f7.Thm_HKOT23_BHH_pureHaar_moments_of_unitary_commutant_span
import Theorems.hex_41.hex_ed.Thm_HKOT23_BHH_unitary_tensor_commutant_mem_permutation_span
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (r : ℕ) :
    (∀ i j,Integrable (fun v => tensorPower (outer v) r i j) (pureHaar H)) ∧
      (Matrix.of fun i j => ∫ v,tensorPower (outer v) r i j ∂pureHaar H)=
        (1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),permutationOp d r π := by
  exact HKOT23.BHH.pureHaar_moments_of_unitary_commutant_span hd H r
    HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span
