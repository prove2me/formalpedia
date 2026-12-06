-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_shift
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T17:55:37.198212+00:00
-- url     : https://prove2.me/submissions/e91772e7-856e-4c12-ae1b-dad679e15923

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

/-- The step-`h` Hausdorff difference sum `∑ i, (-1)^i C(j,i) g (x + i * h)`. -/
noncomputable def hsumh (j : ℕ) (g : ℝ → ℝ) (x : ℝ) (h : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (x + i * h)

theorem hsumh_zero (g : ℝ → ℝ) (x : ℝ) (h : ℝ) : hsumh 0 g x h = g x := by
  simp [hsumh]

theorem hsumh_neg (j : ℕ) (g : ℝ → ℝ) (x : ℝ) (h : ℝ) :
    hsumh j (-g) x h = - hsumh j g x h := by
  simp only [hsumh, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem hsumh_succ_sub (j : ℕ) (g : ℝ → ℝ) (x : ℝ) (h : ℝ) :
    hsumh (j + 1) g x h = hsumh j g x h - hsumh j g (x + h) h := by
  have step1 : ∀ i : ℕ, (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h)
      = (-1) * ((-1 : ℝ) ^ i * (j.choose i : ℝ) * g ((x + h) + (i : ℝ) * h))
        + (-1) * ((-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h)) := by
    intro i
    rw [Nat.choose_succ_succ]
    push_cast
    have hx : x + ((i : ℝ) + 1) * h = (x + h) + (i : ℝ) * h := by ring
    rw [hx]
    ring
  have step2 : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h)
      = - hsumh j g (x + h) h + (hsumh j g x h - g x) := by
    rw [Finset.sum_congr rfl (fun i _ => step1 i), Finset.sum_add_distrib]
    have hA : ∑ i ∈ Finset.range (j + 1), (-1) * ((-1 : ℝ) ^ i * (j.choose i : ℝ) * g ((x + h) + (i : ℝ) * h))
        = - hsumh j g (x + h) h := by
      rw [← Finset.mul_sum]
      simp [hsumh]
    have hB : ∑ i ∈ Finset.range (j + 1), (-1) * ((-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h))
        = hsumh j g x h - g x := by
      have hB1 : ∀ i : ℕ, (-1) * ((-1 : ℝ) ^ i * (j.choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h))
          = (-1 : ℝ) ^ (i + 1) * (j.choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h) := by
        intro i; ring
      rw [Finset.sum_congr rfl (fun i _ => hB1 i)]
      have hB2 : ∑ i ∈ Finset.range (j + 2), (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (x + (i : ℝ) * h)
          = hsumh j g x h := by
        rw [Finset.sum_range_succ]
        have hz : (j.choose (j + 1) : ℝ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]; simp
        rw [hz]; simp [hsumh]
      rw [Finset.sum_range_succ'] at hB2
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero,
        zero_mul, add_zero] at hB2
      have hB3 : (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * (j.choose (i + 1) : ℝ)
            * g (x + ((i : ℝ) + 1) * h))
          = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * (j.choose (i + 1) : ℝ)
            * g (x + ((i + 1 : ℕ) : ℝ) * h) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        push_cast
        ring_nf
      rw [hB3]
      linarith [hB2]
    rw [hA, hB]
  have step3 : hsumh (j + 1) g x h
      = g x + ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * g (x + ((i : ℝ) + 1) * h) := by
    have e0 : hsumh (j + 1) g x h
        = g x + ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ)
            * g (x + ((i + 1 : ℕ) : ℝ) * h) := by
      rw [hsumh, Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero,
        zero_mul, add_zero]
      exact add_comm _ _
    rw [e0]
    refine congrArg _ (Finset.sum_congr rfl (fun i _ => ?_))
    push_cast
    ring_nf
  rw [step3, step2]
  ring

theorem iteratedDeriv_neg (n : ℕ) (g : ℝ → ℝ) :
    iteratedDeriv n (-g) = - iteratedDeriv n g := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    funext x
    have e1 : iteratedDeriv (n + 1) (-g) x = deriv (iteratedDeriv n (-g)) x := by
      rw [iteratedDeriv_succ]
    have e2 : iteratedDeriv (n + 1) g x = deriv (iteratedDeriv n g) x := by
      rw [iteratedDeriv_succ]
    rw [e1, Pi.neg_apply, e2, ih, deriv.neg]

/-- Smoothness of the derivative on the open half-line: if `f` is `C^∞` on
`Ioi 0` (in the `ContDiffOn` sense), so is `deriv f`. Proved through
`fderivWithin` on the open set, where `deriv` agrees with `derivWithin`. -/
theorem contDiffOn_deriv_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) (Set.Ioi 0) := by
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ f (Set.Ioi 0)) (Set.Ioi 0) :=
    hf.fderivWithin (uniqueDiffOn_Ioi 0) (by simp)
  have happ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderivWithin ℝ f (Set.Ioi 0) x 1) (Set.Ioi 0) :=
    hfd.clm_apply contDiffOn_const
  refine happ.congr (fun x hx => ?_)
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]
  rfl

/-- The v2 completely monotone predicate is preserved by `f ↦ -deriv f`. -/
theorem cm_neg_deriv {f : ℝ → ℝ}
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) :
    StochasticOrders.LaplaceTransform.CompletelyMonotone (- deriv f) := by
  obtain ⟨hcd, hsign⟩ := hf
  constructor
  · exact (contDiffOn_deriv_Ioi hcd).neg
  · intro n x hx
    have h1 : iteratedDeriv n (- deriv f) x = - iteratedDeriv (n + 1) f x := by
      rw [iteratedDeriv_neg, iteratedDeriv_succ', Pi.neg_apply]
    rw [h1]
    have h2 := hsign (n + 1) x hx
    have h3 : (-1 : ℝ) ^ n * (- iteratedDeriv (n + 1) f x) = (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) f x := by
      rw [pow_succ]; ring
    rw [h3]; exact h2

theorem cm_differentiableAt {g : ℝ → ℝ}
    (hg : StochasticOrders.LaplaceTransform.CompletelyMonotone g) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ g y :=
  (hg.1.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hy)

theorem deriv_hsumh_at {j : ℕ} {g : ℝ → ℝ}
    (hg : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ g y) {x : ℝ} (hx : 0 < x) {h : ℝ} (hh : 0 ≤ h) :
    deriv (fun y => hsumh j g y h) x = hsumh j (deriv g) x h := by
  have hterm : ∀ i : ℕ, deriv (fun y : ℝ => g (y + (i : ℝ) * h)) x
      = deriv g (x + (i : ℝ) * h) := by
    intro i
    have h1 : HasDerivAt (fun y : ℝ => y + (i : ℝ) * h) 1 x := by
      simpa using (hasDerivAt_id x).add_const ((i : ℝ) * h)
    have hpos : 0 < x + (i : ℝ) * h := by
      have hnn : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh
      linarith
    have h2 : HasDerivAt (fun y : ℝ => g (y + (i : ℝ) * h)) (deriv g (x + (i : ℝ) * h) * 1) x :=
      ((hg (x + (i : ℝ) * h) hpos).hasDerivAt).comp x h1
    rw [mul_one] at h2
    exact h2.deriv
  have hda : ∀ i : ℕ, DifferentiableAt ℝ (fun y : ℝ => g (y + (i : ℝ) * h)) x := by
    intro i
    have h1 : HasDerivAt (fun y : ℝ => y + (i : ℝ) * h) 1 x := by
      simpa using (hasDerivAt_id x).add_const ((i : ℝ) * h)
    have hpos : 0 < x + (i : ℝ) * h := by
      have hnn : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh
      linarith
    have h2 : HasDerivAt (fun y : ℝ => g (y + (i : ℝ) * h)) (deriv g (x + (i : ℝ) * h) * 1) x :=
      ((hg (x + (i : ℝ) * h) hpos).hasDerivAt).comp x h1
    exact h2.differentiableAt
  have hd : ∀ i ∈ Finset.range (j + 1), DifferentiableAt ℝ
      (fun y : ℝ => (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (y + (i : ℝ) * h)) x := by
    intro i _
    apply DifferentiableAt.const_mul
    exact hda i
  show deriv (fun y => ∑ i ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (y + (i : ℝ) * h)) x =
    ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * deriv g (x + (i : ℝ) * h)
  rw [deriv_fun_sum hd]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [deriv_const_mul _ (hda i), hterm i]

theorem diffAt_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (differentiableAt_const (0 : ℝ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem contOn_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun y => ∑ i ∈ s, f i y) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (continuousOn_const (c := (0 : ℝ)) (s := t))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem hsumh_differentiableAt {j : ℕ} {g : ℝ → ℝ}
    (hg : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ g y) {x : ℝ} (hx : 0 < x) {h : ℝ} (hh : 0 ≤ h) :
    DifferentiableAt ℝ (fun y => hsumh j g y h) x := by
  show DifferentiableAt ℝ (fun y => ∑ i ∈ Finset.range (j + 1),
    (-1 : ℝ) ^ i * (j.choose i : ℝ) * g (y + (i : ℝ) * h)) x
  apply diffAt_sum
  intro i _
  apply DifferentiableAt.const_mul
  have hpos : 0 < x + (i : ℝ) * h := by
    have hnn : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh
    linarith
  have h1 : HasDerivAt (fun y : ℝ => y + (i : ℝ) * h) 1 x := by
    simpa using (hasDerivAt_id x).add_const ((i : ℝ) * h)
  have h2 : HasDerivAt (fun y : ℝ => g (y + (i : ℝ) * h)) (deriv g (x + (i : ℝ) * h) * 1) x :=
    ((hg (x + (i : ℝ) * h) hpos).hasDerivAt).comp x h1
  exact h2.differentiableAt

theorem hsumh_nonneg : ∀ (j : ℕ) (g : ℝ → ℝ),
    StochasticOrders.LaplaceTransform.CompletelyMonotone g →
    ∀ (x : ℝ), 0 < x → ∀ (h : ℝ), 0 < h → 0 ≤ hsumh j g x h := by
  intro j
  induction j with
  | zero =>
    intro g hg x hx h _
    rw [hsumh_zero]
    have h0 := hg.2 0 x hx
    simpa [iteratedDeriv_zero] using h0
  | succ j ih =>
    intro g hg x hx h hh
    have hdiff : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ g y :=
      fun y hy => cm_differentiableAt hg hy
    have hftc : hsumh j g (x + h) h - hsumh j g x h
        = ∫ t in (0 : ℝ)..h, hsumh j (deriv g) (x + t) h := by
      have e1 : ∫ t in (0 : ℝ)..h, hsumh j (deriv g) (x + t) h
          = ∫ t in x..(x + h), hsumh j (deriv g) t h := by
        simpa using (intervalIntegral.integral_comp_add_left
          (f := fun t => hsumh j (deriv g) t h) (a := 0) (b := h) x)
      have e2 : ∫ t in x..(x + h), hsumh j (deriv g) t h
          = ∫ t in x..(x + h), deriv (fun y => hsumh j g y h) t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htpos : 0 < t := by
          have hmem : t ∈ Set.uIcc x (x + h) := ht
          rw [Set.uIcc_of_le (by linarith : x ≤ x + h)] at hmem
          linarith [hmem.1]
        rw [deriv_hsumh_at hdiff htpos hh.le]
      have e3 : ∫ t in x..(x + h), deriv (fun y => hsumh j g y h) t
          = hsumh j g (x + h) h - hsumh j g x h := by
        apply intervalIntegral.integral_deriv_eq_sub
        · intro y hy
          have hypos : 0 < y := by
            rw [Set.uIcc_of_le (by linarith : x ≤ x + h)] at hy
            linarith [hy.1]
          exact hsumh_differentiableAt hdiff hypos hh.le
        · have hcont : ContinuousOn (deriv (fun y => hsumh j g y h)) (Set.uIcc x (x + h)) := by
            rw [Set.uIcc_of_le (by linarith : x ≤ x + h)]
            refine ContinuousOn.congr ?_ (fun y hy => deriv_hsumh_at hdiff (lt_of_lt_of_le hx hy.1) hh.le)
            apply contOn_sum
            intro i _
            apply ContinuousOn.mul continuousOn_const
            apply ContinuousOn.comp (g := deriv g) (f := fun y : ℝ => y + (i : ℝ) * h)
            · exact (contDiffOn_deriv_Ioi hg.1).continuousOn
            · exact continuousOn_id.add continuousOn_const
            · intro y hy
              have hi : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh.le
              show (0 : ℝ) < y + (i : ℝ) * h
              simp only [Set.mem_Icc] at hy
              linarith [hy.1]
          exact hcont.intervalIntegrable
      rw [e1, e2, e3]
    have hnn : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) h → 0 ≤ hsumh j (- deriv g) (x + t) h := by
      intro t ht
      exact ih (- deriv g) (cm_neg_deriv hg) (x + t) (by linarith [ht.1]) h hh
    have hInt : 0 ≤ ∫ t in (0 : ℝ)..h, hsumh j (- deriv g) (x + t) h :=
      intervalIntegral.integral_nonneg hh.le hnn
    have heq : ∫ t in (0 : ℝ)..h, hsumh j (- deriv g) (x + t) h
        = - ∫ t in (0 : ℝ)..h, hsumh j (deriv g) (x + t) h := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      show hsumh j (- deriv g) (x + t) h = - hsumh j (deriv g) (x + t) h
      exact hsumh_neg j (deriv g) (x + t) h
    rw [hsumh_succ_sub]
    linarith [hftc, hInt, heq]

end Kyprianou.Ch09

theorem solution :
  ∀ (f : ℝ → ℝ), StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ (h : ℝ), 0 < h → ∀ j k : ℕ,
      0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (1 + (k + i) * h) := by
  intro f hf h hh j k
  have hknn : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
  have hmain := Kyprianou.Ch09.hsumh_nonneg j f hf (1 + (k : ℝ) * h) (by linarith) h hh
  rw [Kyprianou.Ch09.hsumh] at hmain
  have hsum_eq : (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (1 + ((k : ℝ) + (i : ℝ)) * h))
      = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ)
          * f (1 + (k : ℝ) * h + (i : ℝ) * h) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 2
    ring
  rw [hsum_eq]
  exact hmain
