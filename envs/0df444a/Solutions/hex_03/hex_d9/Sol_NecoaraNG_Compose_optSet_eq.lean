-- Prove2me | solution 1 for NecoaraNG.Compose.optSet_eq
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:41.434259+00:00
-- url     : https://prove2.me/submissions/098bacbd-7ef3-433d-b719-bd0de143b398

import Mathlib
import Definitions.hex_38.hex_9a.Def_NecoaraNG_Compose_Setting

open scoped InnerProductSpace
open NecoaraNG.Compose

theorem solution {n m p : ℕ} (A : NecoaraNG.Chain.E n →L[ℝ] NecoaraNG.Chain.E m) (hA : A ≠ 0) (C : NecoaraNG.Chain.E n →L[ℝ] NecoaraNG.Chain.E p) (d : NecoaraNG.Chain.E p)
    (g : NecoaraNG.Chain.E m → ℝ) (hgdiff : ∀ u, DifferentiableAt ℝ g u) (σg Lg : ℝ) (hσg : 0 < σg)
    (hg : StrongConvexOn Set.univ σg g)
    (hLg : ∀ u v, ‖gradient g u - gradient g v‖ ≤ Lg * ‖u - v‖)
    (xstar : NecoaraNG.Chain.E n) (hxstar : xstar ∈ NecoaraNG.Chain.optSet (polyhedron C d) (fun x => g (A x))) :
    NecoaraNG.Chain.optSet (polyhedron C d) (fun x => g (A x)) =
      {x | A x = A xstar ∧ ∀ i, C x i ≤ d i} := by
  ext x
  constructor
  · intro hx
    refine ⟨?_, hx.1⟩
    by_contra hne
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xstar ∈ polyhedron C d := by
      intro i
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith only [hx.1 i, hxstar.1 i]
    have hmin : g (A xstar) ≤ g (A ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xstar)) :=
      hxstar.2 _ hmid
    rw [map_add, map_smul, map_smul] at hmin
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hlt := (hg.strictConvexOn hσg).2 (Set.mem_univ _) (Set.mem_univ _) hne
      hhalf hhalf (by norm_num)
    have hle : g (A x) ≤ g (A xstar) := hx.2 _ hxstar.1
    simp only [smul_eq_mul] at hlt
    linarith only [hmin, hlt, hle]
  · rintro ⟨heq, hx⟩
    refine ⟨hx, fun y hy => ?_⟩
    change g (A x) ≤ g (A y)
    rw [heq]
    exact hxstar.2 y hy
