-- Prove2me | solution 1 for SymQStab.Nine.sqStrictConvex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:44:29.58674+00:00
-- url     : https://prove2.me/submissions/25946b87-818d-4e05-bf37-4a90d91eae30

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec

theorem solution :
    ∀ (q : ℝ), 1 < q → StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q) := by
  intro q hq
  have hc := strictConvexOn_rpow hq
  have h1 : StrictConvexOn ℝ (Set.Icc (-1:ℝ) 1) (fun t : ℝ => ((1 + t) / 2) ^ q) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have := hc.2 (x := (1 + x) / 2) (y := (1 + y) / 2)
      (by simp only [Set.mem_Ici]; linarith [hx.1]) (by simp only [Set.mem_Ici]; linarith [hy.1])
      (by intro h; apply hxy; linarith) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : (1 + (a * x + b * y)) / 2 = a * ((1 + x) / 2) + b * ((1 + y) / 2) := by
      have : b = 1 - a := by linarith
      subst this; ring
    rw [e]; exact this
  have h2 : StrictConvexOn ℝ (Set.Icc (-1:ℝ) 1) (fun t : ℝ => ((1 - t) / 2) ^ q) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have := hc.2 (x := (1 - x) / 2) (y := (1 - y) / 2)
      (by simp only [Set.mem_Ici]; linarith [hx.2]) (by simp only [Set.mem_Ici]; linarith [hy.2])
      (by intro h; apply hxy; linarith) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : (1 - (a * x + b * y)) / 2 = a * ((1 - x) / 2) + b * ((1 - y) / 2) := by
      have : b = 1 - a := by linarith
      subst this; ring
    rw [e]; exact this
  exact h1.add_convexOn h2.convexOn
