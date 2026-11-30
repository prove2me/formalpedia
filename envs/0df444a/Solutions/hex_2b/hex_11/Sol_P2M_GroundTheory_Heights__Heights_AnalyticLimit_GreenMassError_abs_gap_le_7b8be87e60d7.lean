-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_abs_gap_le_7b8be87e60d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:21:14.08496+00:00
-- url     : https://prove2.me/submissions/9a93d9f8-6922-4672-9448-d87db410a9ff

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
import Theorems.hex_05.hex_75.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_one_le_exp_one_9805f5061f5d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {D : ℕ} {W : Type} [TopologicalSpace W]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
theorem _root_.solution (S : UIData D W) (a : ℕ) (ha : a < D + 1) {t₀ t : ℝ} (ht : 0 < t)
    (htt : t ≤ t₀) (h0 : S.ell₀ ≤ ell t₀) (he : Real.exp 1 ≤ ell t₀) {x : W} (hx : x ∈ S.Yo) :
    |S.gap a ha t₀ t x| ≤
      |S.C₁| * (tail S.Yo S.r (ell t₀)).indicator (fun y => Real.log (S.r y)) x +
        nearBound S.C t₀ := by
  have ht0 : 0 < t₀ := ht.trans_le htt
  have hell : ell t₀ ≤ ell t := Real.log_le_log (inv_pos.2 ht0) (inv_anti₀ ht htt)
  have h0t : S.ell₀ ≤ ell t := h0.trans hell
  have hmono := S.mono ⟨a, ha⟩ t t₀ ht htt h0 x
  have hgap : 0 ≤ S.gap a ha t₀ t x := by
    unfold UIData.gap
    linarith
  rw [abs_of_nonneg hgap]
  have hE := le_abs_self (errE S.C t₀)
  have hCE : S.C * errE S.C t₀ ≤ |S.C| * |errE S.C t₀| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hr13 : 0 ≤ t₀ ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht0.le _
  have hEa := abs_nonneg (errE S.C t₀)
  have hCa : 0 ≤ |S.C| * |errE S.C t₀| := by positivity
  have h1e := one_le_exp_one
  unfold nearBound
  by_cases hr : S.r x ≤ ell t₀
  · have hn := S.near ⟨a, ha⟩ t₀ ht0 h0 x hx hr
    have hl := S.lim_le ⟨a, ha⟩ t ht h0t x hx
    have hind : 0 ≤ |S.C₁| * (tail S.Yo S.r (ell t₀)).indicator (fun y => Real.log (S.r y)) x :=
      mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun y hy => Real.log_nonneg (by
        have := hy.2
        linarith)) x)
    unfold UIData.gap
    linarith
  · replace hr := not_le.mp hr
    have hmem : x ∈ tail S.Yo S.r (ell t₀) := ⟨hx, hr.le⟩
    rw [Set.indicator_of_mem hmem]
    have hlog : 0 ≤ Real.log (S.r x) := Real.log_nonneg (by linarith)
    have h1 := (S.form ⟨a, ha⟩ t₀ ht0 h0).1.u_nonpos x hx
    have h2 := (S.form ⟨a, ha⟩ t ht h0t).1.le_u x hx
    have h3 : S.C₁ * Real.log (S.r x) ≤ |S.C₁| * Real.log (S.r x) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hlog
    unfold UIData.gap
    linarith
end GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
