-- Prove2me | solution 1 for GlobalTheory.MangoldtSeries.rpow_diff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:37:40.417113+00:00
-- url     : https://prove2.me/submissions/15ca0952-3a9b-403f-ae9c-b4e466924cde

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0ZeroFreeRegionBoundStatement
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogDerivSeriesOfExplicit
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.MangoldtSeries
namespace GlobalTheory.MangoldtSeries
theorem _root_.solution (x s : ℝ) (hx : 1 ≤ x) (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    |x ^ (-s) - (x + 1) ^ (-s)| ≤ 2 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hsplit : (x + 1) ^ (-s) = x ^ (-s) * (x / (x + 1)) ^ s := by
    rw [Real.div_rpow hx0.le hx1.le, Real.rpow_neg hx0.le, Real.rpow_neg hx1.le]
    have : 0 < x ^ s := Real.rpow_pos_of_pos hx0 s
    have : 0 < (x + 1) ^ s := Real.rpow_pos_of_pos hx1 s
    field_simp
  have ht1 : (x / (x + 1)) ^ s ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rw [div_le_one hx1]; linarith) (by linarith)
  have hu : -1 ≤ -1 / (x + 1) := by
    rw [neg_div, neg_le_neg_iff, div_le_one hx1]; linarith
  have hb := one_add_mul_self_le_rpow_one_add hu h1
  have he : 1 + -1 / (x + 1) = x / (x + 1) := by field_simp; ring
  rw [he] at hb
  have htb : 1 - s / (x + 1) ≤ (x / (x + 1)) ^ s := by
    have : s * (-1 / (x + 1)) = -(s / (x + 1)) := by ring
    linarith
  have ha : 0 < x ^ (-s) := Real.rpow_pos_of_pos hx0 _
  have ha1 : x ^ (-s) ≤ 1 / x := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  rw [hsplit]
  have hnn : 0 ≤ x ^ (-s) - x ^ (-s) * (x / (x + 1)) ^ s := by nlinarith
  rw [abs_of_nonneg hnn]
  have h3 : s / (x + 1) ≤ 2 / x := by
    rw [div_le_div_iff₀ hx1 hx0]; nlinarith
  calc x ^ (-s) - x ^ (-s) * (x / (x + 1)) ^ s = x ^ (-s) * (1 - (x / (x + 1)) ^ s) := by ring
    _ ≤ (1 / x) * (s / (x + 1)) :=
        mul_le_mul ha1 (by linarith) (by linarith) (by positivity)
    _ ≤ (1 / x) * (2 / x) := by gcongr
    _ = 2 / x ^ 2 := by ring
end GlobalTheory.MangoldtSeries
