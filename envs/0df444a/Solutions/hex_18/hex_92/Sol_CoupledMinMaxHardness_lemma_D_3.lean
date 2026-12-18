-- Prove2me | solution 1 for CoupledMinMaxHardness.lemma_D_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:42:20.404483+00:00
-- url     : https://prove2.me/submissions/0ca3c40e-ca61-4380-bd10-2f76065b89e1

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

set_option autoImplicit false

open CoupledMinMaxHardness in
theorem solution {d n : ℕ} [NeZero n] (h : Fin n → (Fin d → ℝ) → ℝ) (Lc : Fin n → ℝ)
    (hh : ∀ i, ∀ x y : Fin d → ℝ, |h i x - h i y| ≤ Lc i * nrm (x - y)) :
    ∀ x y : Fin d → ℝ,
      |Finset.univ.sup' Finset.univ_nonempty (fun i => h i x) -
        Finset.univ.sup' Finset.univ_nonempty (fun i => h i y)| ≤
      Finset.univ.sup' Finset.univ_nonempty Lc * nrm (x - y) := by
  have key : ∀ x y : Fin d → ℝ,
      Finset.univ.sup' Finset.univ_nonempty (fun i => h i x) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i => h i y) +
          Finset.univ.sup' Finset.univ_nonempty Lc * nrm (x - y) := by
    intro x y
    refine Finset.sup'_le _ _ fun i hi => ?_
    have h1 : h i x - h i y ≤ Lc i * nrm (x - y) := (le_abs_self _).trans (hh i x y)
    have h2 : h i y ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => h i y) :=
      Finset.le_sup' (fun i => h i y) hi
    have h3 : Lc i ≤ Finset.univ.sup' Finset.univ_nonempty Lc := Finset.le_sup' Lc hi
    have h4 : 0 ≤ nrm (x - y) := Real.sqrt_nonneg _
    nlinarith
  intro x y
  have hs : nrm (y - x) = nrm (x - y) := by
    unfold nrm; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]; ring
  rw [abs_sub_le_iff]
  constructor
  · linarith [key x y]
  · have := key y x; rw [hs] at this; linarith
