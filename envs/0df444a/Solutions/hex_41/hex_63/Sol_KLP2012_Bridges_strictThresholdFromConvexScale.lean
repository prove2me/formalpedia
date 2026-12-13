-- Prove2me | solution 1 for KLP2012.Bridges.strictThresholdFromConvexScale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:33:30.541709+00:00
-- url     : https://prove2.me/submissions/ea7da9b1-69e0-4704-8e6f-4868cb4faa8f

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace
open MeasureTheory Set Filter KLP2012
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (q δ φ : ℝ) (hφ : 0<φ)
    (hc : ContDiffOn ℝ 2 W (Ioi 0))
    (hW : ∀ x>0,0 < iteratedDeriv 2 W x)
    (hi : IntegrableOn (fun x=>Real.exp (-φ*x)*deriv W x) (Ioi (0:ℝ))) :
    (∀ b≥(0:ℝ),∀ y>b,hFunction V W q δ φ b<hFunction V W q δ φ y) ∧
    bStar V W q δ φ=0 := by
  let f (b x : ℝ) := Real.exp (-φ*x)*deriv W (b+x)
  have hD := hc.deriv_of_isOpen (m:=1) isOpen_Ioi (by decide)
  have hstrict : StrictMonoOn (deriv W) (Ioi (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ)) hD.continuousOn
    intro x hx
    change 0<deriv (deriv W) x
    have H := hW x (by simpa using hx)
    simpa only [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using H
  have hh (b : ℝ) (hb : 0≤b) :
      IntegrableOn (f b) (Ioi (0:ℝ)) ∧ hFunction V W q δ φ b=φ*(∫ x in Ioi (0:ℝ),f b x) := by
    have h := RefractedLevy2010.Bridges.translateTailLaplace (deriv W) φ b 0
      (hi.mono_set (by rw [add_zero]; exact Ioi_subset_Ioi hb))
    refine ⟨h.1,?_⟩
    unfold RefractedLevy2010.tailLaplace at h
    unfold hFunction f
    rw [h.2,add_zero]
    ring
  have hH (b : ℝ) (hb : 0≤b) (y : ℝ) (hy : b<y) :
      hFunction V W q δ φ b<hFunction V W q δ φ y := by
    have H (t : ℝ) (ht : 0<t) : f b t<f y t :=
      mul_lt_mul_of_pos_left (hstrict (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) (by linarith)) (Real.exp_pos _)
    let F (t : ℝ) := f y t-f b t
    have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] F := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ:=(volume : Measure ℝ))] with t ht
      exact sub_nonneg.mpr (H t ht).le
    have hI : IntegrableOn F (Ioi (0:ℝ)) := (hh y (hb.trans hy.le)).1.sub (hh b hb).1
    have hPos : 0 < ∫ t in Ioi (0:ℝ),F t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hn hI]
      refine (by simp : (0:ℝ≥0∞)<volume (Ioi (0:ℝ))).trans_le (measure_mono ?_)
      intro t ht
      exact ⟨(sub_pos.mpr (H t ht)).ne',ht⟩
    have hS : 0<(∫ t in Ioi (0:ℝ),f y t)-(∫ t in Ioi (0:ℝ),f b t) := by
      have hE : (∫ t in Ioi (0:ℝ),F t)=(∫ t in Ioi (0:ℝ),f y t)-(∫ t in Ioi (0:ℝ),f b t) :=
        integral_sub (hh y (hb.trans hy.le)).1 (hh b hb).1
      rwa [hE] at hPos
    rw [(hh b hb).2,(hh y (hb.trans hy.le)).2]
    exact mul_lt_mul_of_pos_left (sub_pos.mp hS) hφ
  refine ⟨hH,?_⟩
  have hBest : IsGreatest (bMinimizers V W q δ φ) 0 := by
    refine ⟨⟨le_rfl,?_⟩,?_⟩
    · intro y hy
      rcases hy.eq_or_lt with H|H
      · simp [H]
      · exact (hH 0 le_rfl y H).le
    · intro y hy
      by_contra! h
      exact (hH 0 le_rfl y h).not_ge (hy.2 0 le_rfl)
  exact hBest.csSup_eq
