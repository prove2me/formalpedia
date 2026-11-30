-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.sum_bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:13:17.35473+00:00
-- url     : https://prove2.me/submissions/dbdedbd9-d001-4e43-bc24-9a8078a1706d

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_05.hex_61.Thm_Formalism_MainNotions_TwistedPlaces_nV_le
import Theorems.hex_fd.hex_5b.Thm_Formalism_MainNotions_TwistedPlaces_lStar_part1
import Theorems.hex_47.hex_6c.Thm_Formalism_MainNotions_TwistedPlaces_log_lStar_le
import Theorems.hex_00.hex_64.Thm_Formalism_MainNotions_TwistedPlaces_seven_lt_lStar
import Theorems.hex_3b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_le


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
theorem _root_.solution (T : Finset ℕ) (hT : ∀ l ∈ T, 1 ≤ l ∧ (l : ℝ) ≤ lStar L) :
    ∑ l ∈ T, Real.log l * bbB L C ≤ C * D.R.f * D.R.m * L.sc.b * large₂ L := by
  have hls := seven_lt_lStar L P
  have hs := Sums.sum_log_le T (lStar L) (by linarith)
  rw [Finset.filter_true_of_mem (fun l hl => hT l hl)] at hs
  have hlog := log_lStar_le L
  have hbb0 : 0 ≤ bbB L C := by unfold bbB; have := Lg_nonneg L; positivity
  have h1 := lStar_part1 L
  have hnV := nV_le D
  rw [← Finset.sum_mul]
  have hL0 := Lg_nonneg L
  calc (∑ l ∈ T, Real.log l) * bbB L C ≤ (lStar L * large₂ L) * bbB L C := by
        apply mul_le_mul_of_nonneg_right _ hbb0
        exact hs.trans (mul_le_mul_of_nonneg_left hlog (by linarith))
    _ = C * D.R.f * large₂ L * (lStar L * ((D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * D.R.nV * large₂ L ^ 2)) := by
        unfold bbB; ring
    _ ≤ C * D.R.f * large₂ L * (lStar L * ((D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) *
          large₂ L ^ 2)) := by
        gcongr
    _ ≤ C * D.R.f * large₂ L * (D.R.m * L.sc.b) := by
        apply mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * D.R.f * D.R.m * L.sc.b * large₂ L := by ring
end Formalism.MainNotions.TwistedPlaces
