-- Prove2me | solution 1 for HKOT23.BHH.safe_split_frame_product_budget
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:10:44.730769+00:00
-- url     : https://prove2.me/submissions/0a93925e-951c-407f-97e4-47b9bb934d21

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_f1.hex_1e.Def_HKOT23Verified_HKOT23BHHSplitFrameMixing
import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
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
import Theorems.hex_fb.hex_a5.Thm_HKOT23_BHH_permutation_split_frame_product_norm
import Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
import Theorems.hex_ef.hex_d8.Thm_HKOT23_BHH_safeMixingWindow_frame_factor
import Theorems.hex_b1.hex_d9.Thm_HKOT23_BHH_safe_window_mixing_threshold
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.BHH.splitChainNormed
attribute [local instance] HKOT23.BHH.splitChainInner
attribute [local instance] HKOT23.BHH.splitChainComplete
section
set_option autoImplicit false

namespace HKOT23.BHH

theorem safeMixingWindow_moment_margin {r : ℕ} (hr : 0 < r) :
    2*r^2 ≤ 2^safeMixingWindow r := by
  have hp := (safeMixingWindow_bounds hr).2.2
  have h23 : r^2 ≤ r^3 := pow_le_pow_right' (by omega : 1 ≤ r) (by omega)
  nlinarith





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace
attribute [local instance] HKOT23.BHH.splitChainNormed
attribute [local instance] HKOT23.BHH.splitChainInner
attribute [local instance] HKOT23.BHH.splitChainComplete

theorem solution {r : ℕ} (hr : 0 < r)
    (n : ℕ) (hn : HKOT23.BHH.safeMixingWindow r-1 ≤ n) :
    ‖HKOT23.BHH.splitLocalFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)*
      (HKOT23.BHH.splitPrefixFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r)-
        HKOT23.BHH.splitGlobalFrame (HKOT23.BHH.permutationVector 2 r) n (HKOT23.BHH.safeMixingWindow r))‖+
      5*(r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r ≤
        1/(2*Real.sqrt (HKOT23.BHH.safeMixingWindow r)) := by
  have hf := HKOT23.BHH.safeMixingWindow_frame_factor hr n hn
  have hnR : (r:ℝ)^2 ≤ (2:ℝ)^n :=
    (div_le_one (by positivity)).mp (by linarith : (r:ℝ)^2/(2:ℝ)^n ≤ 1)
  have hellR : (r:ℝ)^2 ≤ (2:ℝ)^HKOT23.BHH.safeMixingWindow r := by
    have h := HKOT23.BHH.safeMixingWindow_moment_margin hr
    have hh : r^2 ≤ 2^HKOT23.BHH.safeMixingWindow r := by omega
    exact_mod_cast hh
  have hp := HKOT23.BHH.permutation_split_frame_product_norm (d := 2) (by decide) r n
    (HKOT23.BHH.safeMixingWindow r) (by simpa only [Nat.cast_ofNat] using hnR)
    (by simpa only [Nat.cast_ofNat] using hellR)
  norm_num only [Nat.cast_ofNat] at hp
  calc
    _ ≤ 2*((r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r)+
        5*(r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r :=
      add_le_add (hp.trans (mul_le_mul_of_nonneg_right hf (by positivity))) le_rfl
    _ = 7*(r:ℝ)^2/(2:ℝ)^HKOT23.BHH.safeMixingWindow r := by ring
    _ ≤ _ := HKOT23.BHH.safe_window_mixing_threshold hr
