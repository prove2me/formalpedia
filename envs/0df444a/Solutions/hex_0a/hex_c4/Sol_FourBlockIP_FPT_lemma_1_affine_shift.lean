-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_1_affine_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:29:02.461595+00:00
-- url     : https://prove2.me/submissions/740cf8cd-c28d-4c15-a7ed-9193fdcc5018

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity

open FourBlockIP.FPT

theorem solution {m : ℕ} (f : (Fin m → ℤ) → ℝ) (hf : IntMidpointConvex f)
    (a : Fin m → ℝ) (c : ℝ) :
    IntMidpointConvex (fun x => f x - ((∑ j, a j * (x j : ℝ)) + c)) := by
  intro x p
  have h := hf x p
  have hlin : (∑ j, a j * (((x - p) j : ℤ) : ℝ)) + (∑ j, a j * (((x + p) j : ℤ) : ℝ)) =
      2 * ∑ j, a j * ((x j : ℤ) : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]; ring
  simp only
  linarith
