-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_fixed_point_nonempty_cluster
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:48:03.310437+00:00
-- url     : https://prove2.me/submissions/0fba5a7e-0906-479c-9bd7-af0a3eaf3474

import Mathlib.Analysis.Real.Sqrt
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Theorems.hex_23.hex_e3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_free_page_endpoints

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution
    (G : SimpleGraph V) [dG : DecidableRel G.Adj]
    (hG : 1 ≤ nu G) :
    (tau G : ℝ) + (5 / 132 : ℝ) ≤
      ((85 + Real.sqrt 382633) / 264 : ℝ) * (nu G : ℝ) := by
  classical
  have hdG : dG = (fun x y => Classical.propDecidable (G.Adj x y)) :=
    Subsingleton.elim _ _
  subst dG
  let r : ℝ := (85 + Real.sqrt 382633) / 264
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 382633 by norm_num)
  have rlo : (2.665 : ℝ) ≤ r := by
    dsimp [r]
    nlinarith [Real.sqrt_nonneg (382633 : ℝ)]
  have rhi : r ≤ (13 / 4 : ℝ) := by
    dsimp [r]
    nlinarith
  have req : (132 * r + 267) * r = 352 * r + 711 := by
    dsimp [r]
    nlinarith
  let val (H : SimpleGraph V) : ℝ :=
    (tau H : ℝ) + (5 / 132 : ℝ) - r * (nu H : ℝ)
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter (fun H : SimpleGraph V => 1 ≤ nu H)
  have hg : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩
  obtain ⟨H, hh, hm⟩ := Finset.exists_max_image S val ⟨G, hg⟩
  have hh' : 1 ≤ nu H := (Finset.mem_filter.mp hh).2
  suffices val H ≤ 0 by
    exact sub_nonpos.mp ((hm G hg).trans this)
  obtain ⟨J, d, hj⟩ := free_page_endpoints H hh'
  have hd : d = (fun x y => Classical.propDecidable (J.Adj x y)) :=
    Subsingleton.elim _ _
  subst d
  have h1 :
      531 * (tau H : ℝ) + 20 + 6 * (nu J : ℝ) ≤
      1415 * (nu H : ℝ) + 3 * (tau J : ℝ) := by
    exact_mod_cast hj.1
  have h2 :
      2784 * (tau H : ℝ) + 105 + 39 * (nu J : ℝ) ≤
      7420 * (nu H : ℝ) + 12 * (tau J : ℝ) := by
    exact_mod_cast hj.2
  by_cases hz : nu J = 0
  · have htauJ0 : tau J = 0 := by
      have hcov : IsTriangleCover J ∅ := fun T hT _ => by
        have h1' : 1 ≤ nu J := by simpa using card_le_nu (isTrianglePacking_singleton hT)
        omega
      have hle : tau J ≤ (∅ : Finset (Sym2 V)).card := tau_le_card hcov
      simp at hle
      exact hle
    rw [hz, htauJ0, Nat.cast_zero] at h1
    have hk : (1 : ℝ) ≤ nu H := by exact_mod_cast hh'
    dsimp [val]
    nlinarith [mul_nonneg (sub_nonneg.mpr rlo)
      (show (0 : ℝ) ≤ nu H by linarith)]
  have hle := hm J (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Nat.one_le_iff_ne_zero.mpr hz⟩)
  have hcontra : (132 * r + 267) * val H ≤ 3 * val J := by
    dsimp [val]
    linarith only [
      mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 13 - 4 * r by linarith),
      mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ r - 2 by linarith),
      congrArg (fun x => x * (nu H : ℝ)) req]
  by_contra! hp
  nlinarith [mul_pos (show (0 : ℝ) < 132 * r + 267 - 3 by linarith) hp]
