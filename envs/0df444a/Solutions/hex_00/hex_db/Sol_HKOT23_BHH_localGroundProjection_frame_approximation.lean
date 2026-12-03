-- Prove2me | solution 1 for HKOT23.BHH.localGroundProjection_frame_approximation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:24:14.222007+00:00
-- url     : https://prove2.me/submissions/550e31c2-dc55-48cf-a9b1-621b551047ae

import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_ee.hex_1b.Thm_HKOT23_BHH_localGroundProjection_eq_Haar
import Theorems.hex_60.hex_8e.Thm_HKOT23_BHH_permutationMomentProjection_eq_Haar
import Theorems.hex_92.hex_4b.Thm_HKOT23_BHH_permutation_moment_frame_projection_bound
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace HKOT23.BHH









/-- BHH16 (55) for the actual Hamiltonian ground-space projection. -/
theorem actual_ground_frame_approximation {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (hk : ((k+1:ℕ):ℝ)^2 ≤ (2:ℝ)^b) :
    ‖permutationMomentFrame (2^b) k-canonicalHaarMomentMatrix (2^b) k‖ ≤
      ((k+1:ℕ):ℝ)^2/(2:ℝ)^b := by
  have h := permutation_moment_frame_projection_bound (Nat.two_pow_pos b) k
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hk)
  rw [permutationMomentProjection_eq_Haar (Nat.two_pow_pos b)] at h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (hk : ((k+1:ℕ):ℝ)^2 ≤ (2:ℝ)^b) :
    ‖HKOT23.BHH.permutationMomentFrame (2^b) k-HKOT23.BHH.localGroundProjection hb k‖ ≤
      ((k+1:ℕ):ℝ)^2/(2:ℝ)^b := by
  rw [HKOT23.BHH.localGroundProjection_eq_Haar]
  exact HKOT23.BHH.actual_ground_frame_approximation hb k hk
