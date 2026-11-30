-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.ranks_le_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:03:39.799069+00:00
-- url     : https://prove2.me/submissions/c5afb0c1-bdd8-41bd-9a61-1214611f201f

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_66.hex_ac.Thm_Formalism_MainNotions_TwistedPlaces_xC_le_U
import Theorems.hex_af.hex_e9.Thm_Formalism_MainNotions_TwistedPlaces_one_le_U

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : (D.R.n : ℝ) ≤ Ub L C ∧ (D.R.k : ℝ) ≤ Ub L C ∧ (D.R.t : ℝ) ≤ Ub L C ∧
    (D.R.m : ℝ) ≤ Ub L C ∧ (D.R.f : ℝ) ≤ 2 * Ub L C ∧ (D.R.r : ℝ) ≤ 2 * Ub L C ∧
    (D.R.N D.R.m : ℝ) + D.R.t ≤ 4 * Ub L C ^ 2 ∧ (D.R.nV : ℝ) ≤ 4 * Ub L C ^ 2 := by
  have hP' := hPar
  unfold ParametersPolynomiallyBounded at hP'
  obtain ⟨-, -, hk, hn, ht, -, -, -⟩ := hP'
  have hU := xC_le_U L hC P hPar hL
  have hU1 := one_le_U L hC P hPar hL
  have hkU : (D.R.k : ℝ) ≤ Ub L C := le_trans hk hU
  have hnU : (D.R.n : ℝ) ≤ Ub L C := le_trans hn hU
  have htU : (D.R.t : ℝ) ≤ Ub L C := le_trans ht hU
  have hmk : D.R.m ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hmU : (D.R.m : ℝ) ≤ Ub L C := le_trans (by exact_mod_cast hmk) hkU
  have hrk : D.R.r ≤ 2 * D.R.k := by show D.R.k + D.R.m - 1 ≤ 2 * D.R.k; omega
  have hrU : (D.R.r : ℝ) ≤ 2 * Ub L C := by
    have : (D.R.r : ℝ) ≤ 2 * (D.R.k : ℝ) := by exact_mod_cast hrk
    linarith
  have hfU : (D.R.f : ℝ) ≤ 2 * Ub L C := by
    have : (D.R.f : ℝ) = 2 * (D.R.n : ℝ) := by exact_mod_cast (show D.R.f = 2 * D.R.n from rfl)
    linarith
  have hN : (D.R.N D.R.m : ℝ) = D.R.k + D.R.m * (D.R.t + 1) := by
    exact_mod_cast (show D.R.N D.R.m = D.R.k + D.R.m * (D.R.t + 1) from rfl)
  have hnV : (D.R.nV : ℝ) = D.R.r + D.R.t := by
    exact_mod_cast (show D.R.nV = D.R.r + D.R.t from rfl)
  have hm0 : (0:ℝ) ≤ D.R.m := by positivity
  have ht0 : (0:ℝ) ≤ D.R.t := by positivity
  have hU0 : (0:ℝ) ≤ Ub L C := by linarith
  have hmt : (D.R.m : ℝ) * (D.R.t + 1) ≤ Ub L C * (Ub L C + 1) :=
    mul_le_mul hmU (by linarith) (by linarith) hU0
  have hUU : Ub L C * 1 ≤ Ub L C * Ub L C := mul_le_mul_of_nonneg_left hU1 hU0
  refine ⟨hnU, hkU, htU, hmU, hfU, hrU, ?_, ?_⟩
  · rw [hN]; nlinarith
  · rw [hnV]; nlinarith
end Formalism.MainNotions.TwistedPlaces
