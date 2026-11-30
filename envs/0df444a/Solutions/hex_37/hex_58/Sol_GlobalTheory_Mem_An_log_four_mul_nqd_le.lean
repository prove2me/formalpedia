-- Prove2me | solution 1 for GlobalTheory.Mem.An.log_four_mul_nqd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:43:26.991911+00:00
-- url     : https://prove2.me/submissions/2aaa3a6c-9585-4109-9dc8-410191c75ff0

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_f1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeThreeModEightGoodStatement
import Definitions.hex_11.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeSevenModSixteenGoodStatement
import Definitions.hex_df.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimePairBoxBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An
namespace GlobalTheory.Mem.An
theorem _root_.solution {x eps : ℝ} {n q d : ℕ} (he : 0 < eps) (he' : eps < 1 / 52)
    (hx : Real.exp 5 ≤ x) (hn1 : 1 ≤ n) (hq1 : 1 ≤ q) (hd1 : 1 ≤ d)
    (hn : (n : ℝ) ≤ 2 * x ^ (2 + 8 * eps)) (hq : (q : ℝ) ≤ GlobalTheoryTheory.X1 x eps) (hd : (d : ℝ) ≤ GlobalTheoryTheory.X2 x eps) :
    Real.log (4 * n * q * d) ≤ 2 * x ^ (eps / 5) * Real.log x ^ 2 := by
  have hx0 : 0 < x := (Real.exp_pos 5).trans_le hx
  have hL : 5 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hy : 1 ≤ x ^ (eps / 5) := Real.one_le_rpow hx1 (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hlq : Real.log q ≤ x ^ (eps / 5) := (Real.log_le_iff_le_exp hq0).2 hq
  have hld : Real.log d ≤ x ^ (eps / 5) * Real.log x ^ 2 := (Real.log_le_iff_le_exp hd0).2 hd
  have hln : Real.log n ≤ Real.log 2 + (2 + 8 * eps) * Real.log x := by
    have := Real.log_le_log hn0 hn
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at this
  have h4 : Real.log 4 ≤ 3 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  have h2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  rw [Real.log_mul (by positivity) hd0.ne', Real.log_mul (by positivity) hq0.ne',
    Real.log_mul (by norm_num) hn0.ne']
  have h3 : (2 + 8 * eps) * Real.log x ≤ 3 * Real.log x :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : 5 * Real.log x ≤ Real.log x ^ 2 := by nlinarith
  have h6 : Real.log x ^ 2 - 1 ≤ x ^ (eps / 5) * (Real.log x ^ 2 - 1) :=
    le_mul_of_one_le_left (by linarith) hy
  nlinarith
end GlobalTheory.Mem.An
