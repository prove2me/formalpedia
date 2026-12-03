-- Prove2me | solution 1 for HKOT23.BHH.canonical_permutation_chain_frame_projection_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:09.570676+00:00
-- url     : https://prove2.me/submissions/e1bc76b5-9806-4988-9fd9-720a00efdf11

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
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
import Theorems.hex_82.hex_7e.Thm_HKOT23_BHH_frame_operator_support_bound
import Theorems.hex_3e.hex_a6.Thm_HKOT23_BHH_permutationChainFrame_gram
import Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis)















/-- BHH16 (55), on the actual tensor-product coefficient space. The
projection is onto the span of the permutation tensor vectors; identifying
this span with the local Hamiltonian ground space is a separate result. -/
theorem permutation_chain_frame_projection_bound {d : ℕ} (hd : 0 < d)
    (r n : ℕ) (H : HaarBasis (d^n)) (hr : (r:ℝ)^2 ≤ (d:ℝ)^n) :
    ‖permutationChainFrame d r n-permutationChainSpanProjection d r n‖ ≤
      (r:ℝ)^2/(d:ℝ)^n := by
  have hGram : ‖(permutationChainFrameMatrix d r n).conjTranspose*
      permutationChainFrameMatrix d r n-1‖ ≤ (r:ℝ)^2/(d:ℝ)^n := by
    rw [permutationChainFrame_gram hd]
    have hh : (r:ℝ)^2 ≤ ((d^n:ℕ):ℝ) := by simpa only [Nat.cast_pow] using hr
    simpa only [Nat.cast_pow] using permutation_gram_operator_bound (pow_pos hd n) H r hh
  exact frame_operator_support_bound (permutationChainFrameMatrix d r n)
    ((r:ℝ)^2/(d:ℝ)^n) (by positivity) hGram

end HKOT23.BHH

end
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {d : ℕ} (hd : 0 < d)
    (r n : ℕ) (hr : (r:ℝ)^2 ≤ (d:ℝ)^n) :
    ‖HKOT23.BHH.permutationChainFrame d r n-HKOT23.BHH.permutationChainSpanProjection d r n‖ ≤
      (r:ℝ)^2/(d:ℝ)^n :=
  HKOT23.BHH.permutation_chain_frame_projection_bound hd r n (HKOT23.BHH.canonicalHaarBasis (d^n)) hr
