-- Prove2me | solution 1 for MindUploadOpen.HeterogeneousStability.box_invariant
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:07:48.026308+00:00
-- url     : https://prove2.me/submissions/a3e88b2c-8cec-4050-bbcc-ae39f82470a9

import Definitions.hex_93.hex_ec.Def_MOP_HeterogeneousStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MindUploadOpen.HeterogeneousStability
theorem solution
    (n : ℕ) (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ) (d u : State n)
    (hd : PositiveLeak d) :
    ForwardInvariant (rateBox d) (rateField W d u) := by
  have barrier : ∀ (y y' : ℝ → ℝ) (c : ℝ), ContinuousOn y (Set.Ici 0) →
      (∀ t, 0 < t → HasDerivAt y (y' t) t) → (∀ t, 0 < t → -c * y t ≤ y' t) →
      0 ≤ y 0 → ∀ t, 0 ≤ t → 0 ≤ y t := by
    intro y y' c hc hd hle h0 t ht
    set g : ℝ → ℝ := fun s => y s * Real.exp (c * s) with hg
    have gd : ∀ s, 0 < s → HasDerivAt g (y' s * Real.exp (c * s) + y s * (Real.exp (c * s) * c)) s := by
      intro s hs
      have h2 : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s := by
        simpa using ((hasDerivAt_id s).const_mul c).exp
      exact (hd s hs).mul h2
    have mono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact hc.mul (by fun_prop)
      · intro s hs; rw [interior_Ici] at hs; exact (gd s hs).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Ici] at hs; rw [(gd s hs).deriv]
        have := hle s hs; have he := Real.exp_pos (c * s)
        have : 0 ≤ (y' s + c * y s) * Real.exp (c * s) := mul_nonneg (by linarith) he.le
        nlinarith
    have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    simp only [hg, mul_zero, Real.exp_zero, mul_one] at this
    have he := Real.exp_pos (c * t)
    by_contra hneg; push_neg at hneg
    have : y t * Real.exp (c * t) < 0 := mul_neg_of_neg_of_pos hneg he
    linarith
  have hclip : ∀ z, 0 ≤ clipped z ∧ clipped z ≤ 1 := by
    intro z; unfold clipped; constructor
    · exact le_max_left _ _
    · exact max_le zero_le_one (min_le_right _ _)
  intro x hx hx0 t ht i
  have di := hd i
  obtain ⟨hc, hder⟩ := hx
  have hci : ContinuousOn (fun s => x s i) (Set.Ici 0) :=
    (continuous_apply i).comp_continuousOn hc
  have hdi : ∀ s, 0 < s → HasDerivAt (fun s => x s i) (rateField W d u (x s) i) s := by
    intro s hs
    have h1 := (hder s (Set.mem_Ici.2 hs.le)).hasDerivAt (Ici_mem_nhds hs)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivAt s h1
  constructor
  · apply barrier (fun s => d i * x s i) (fun s => d i * rateField W d u (x s) i) (d i)
      (continuousOn_const.mul hci) (fun s hs => (hdi s hs).const_mul (d i)) _ (hx0 i).1 t ht
    intro s hs
    have := (hclip ((∑ j, W i j * x s j) + u i)).1
    simp only [rateField]
    nlinarith
  · have := barrier (fun s => 1 - d i * x s i) (fun s => -(d i * rateField W d u (x s) i)) (d i)
      (continuousOn_const.sub (continuousOn_const.mul hci))
      (fun s hs => ((hdi s hs).const_mul (d i)).const_sub 1) ?_ (by linarith [(hx0 i).2]) t ht
    · linarith
    intro s hs
    have := (hclip ((∑ j, W i j * x s j) + u i)).2
    simp only [rateField]
    nlinarith
