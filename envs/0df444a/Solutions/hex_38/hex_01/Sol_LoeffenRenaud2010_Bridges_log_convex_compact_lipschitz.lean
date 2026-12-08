-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.log_convex_compact_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:20:15.373881+00:00
-- url     : https://prove2.me/submissions/010b2066-5cb9-40ac-8544-545dd69172b1

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open Set Metric
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : LoeffenRenaud2010.LogConvex f)
    (hc : ContinuousOn f (Ioi 0)) :
    ∀ a b, 0 < a → a ≤ b →
      ∃ L ≥ (0 : ℝ), ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u-f v| ≤ L*|u-v| := by
  have hcv : ConvexOn ℝ (Ioi 0) f := by
    rcases hf with h0|⟨hp,hl⟩
    · exact (convexOn_const 0 (convex_Ioi _)).congr (fun _ hx => (h0 _ hx).symm)
    · have h : ConvexOn ℝ (Ioi 0) (fun x => Real.exp (Real.log (f x))) := by
        refine ⟨hl.1,?_⟩
        intro x hx y hy a b ha hb hab
        exact (Real.exp_le_exp.mpr (hl.2 hx hy ha hb hab)).trans
          (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)
      exact h.congr (fun x hx => Real.exp_log (hp x hx))
  intro a b ha hab
  let c := (a+b)/2
  let r := b/2
  let ε := a/4
  have hpos : Icc (a/2) (b+a/2) ⊆ Ioi (0 : ℝ) := fun _ h => (by positivity : 0 < a/2).trans_le h.1
  have hs : ball c r ⊆ Icc (a/2) (b+a/2) := by
    intro x hx
    rw [mem_ball,Real.dist_eq,abs_lt] at hx
    dsimp [c,r] at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hsmall : Icc a b ⊆ ball c (r-ε) := by
    intro x hx
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [c,r,ε]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image (hc.abs.mono hpos)
  let M := max 0 L
  have hB (x : ℝ) (hx : dist x c < r) : |f x| ≤ M :=
    (hL ⟨x,hs hx,rfl⟩).trans (le_max_right _ _)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hlip := (hcv.subset (hs.trans hpos) (convex_ball c r)).lipschitzOnWith_of_abs_le hε hB
  have hM : 0 ≤ M := le_max_left _ _
  have hN : 0 ≤ 2*M/ε := by positivity
  refine ⟨2*M/ε,hN,fun u hu v hv => ?_⟩
  have H := hlip.dist_le_mul u (hsmall hu) v (hsmall hv)
  simpa only [Real.dist_eq,Real.coe_toNNReal _ hN] using H
