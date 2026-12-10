-- Prove2me | solution 1 for SymQStab.Nine.sqConvex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:43:15.462817+00:00
-- url     : https://prove2.me/submissions/0d05999a-4feb-4b20-b771-69cf032399d5

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec

theorem solution :
    ∀ (q : ℝ), 1 ≤ q → ConvexOn ℝ (Set.Icc (-1) 1) (Sq q) := by
  intro q hq
  have hc := convexOn_rpow hq
  have h1 : ConvexOn ℝ (Set.Icc (-1:ℝ) 1) (fun t : ℝ => ((1 + t) / 2) ^ q) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have := hc.2 (x := (1 + x) / 2) (y := (1 + y) / 2)
      (by simp only [Set.mem_Ici]; linarith [hx.1]) (by simp only [Set.mem_Ici]; linarith [hy.1]) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : (1 + (a * x + b * y)) / 2 = a * ((1 + x) / 2) + b * ((1 + y) / 2) := by
      have : b = 1 - a := by linarith
      subst this; ring
    rw [e]; exact this
  have h2 : ConvexOn ℝ (Set.Icc (-1:ℝ) 1) (fun t : ℝ => ((1 - t) / 2) ^ q) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have := hc.2 (x := (1 - x) / 2) (y := (1 - y) / 2)
      (by simp only [Set.mem_Ici]; linarith [hx.2]) (by simp only [Set.mem_Ici]; linarith [hy.2]) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : (1 - (a * x + b * y)) / 2 = a * ((1 - x) / 2) + b * ((1 - y) / 2) := by
      have : b = 1 - a := by linarith
      subst this; ring
    rw [e]; exact this
  exact h1.add h2
