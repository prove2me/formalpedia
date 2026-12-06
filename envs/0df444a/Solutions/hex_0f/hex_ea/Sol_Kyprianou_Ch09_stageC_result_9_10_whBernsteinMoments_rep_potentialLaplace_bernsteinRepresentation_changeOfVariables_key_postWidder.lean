-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_postWidder
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T20:27:53.386544+00:00
-- url     : https://prove2.me/submissions/540c8e9d-8f43-4c3f-9826-e9c1b9d5b9fb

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


/-- Bridge: the Hausdorff difference sum at base point `x + k`, step `1`,
is the `hsumh` sum. -/
theorem hsum_eq (f : ℝ → ℝ) (x : ℝ) (j k : ℕ) :
    (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ)))
      = hsumh j f (x + (k : ℝ)) 1 := by
  rw [hsumh]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_one]

/-- The Hausdorff weights of the shifted sequence `k ↦ f (x + k)` are
nonnegative: they are binomial coefficients times `hsumh` values, which are
nonnegative by `hsumh_nonneg` (KEY-SHIFT's core lemma at a general base
point). -/
theorem pw_weight_nonneg (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) (x : ℝ) (hx : 0 < x)
    (m k : ℕ) :
    0 ≤ (m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i *
      ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ))) := by
  rw [hsum_eq]
  have hpos : (0 : ℝ) < x + (k : ℝ) := by
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h1 : (0 : ℝ) < (1 : ℝ) := one_pos
  exact mul_nonneg (Nat.cast_nonneg _)
    (hsumh_nonneg (m - k) f hf (x + (k : ℝ)) hpos (1 : ℝ) h1)

/-- Binomial inversion (the mass identity of B2-W1, hypothesis-free part):
the Hausdorff weights of any sequence sum to its initial value. Adapted
from the B2-W1 proof (fiberwise double-sum evaluation). -/
theorem mass_identity (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
      (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))
      = a 0 := by
  set F : ℕ → ℕ → ℝ := fun k i =>
    (n.choose k : ℝ) * ((-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i)) with hF
  have key : ∀ j : ℕ, ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)
      = (0 : ℝ) ^ j := by
    intro j
    have h := add_pow (-1 : ℝ) 1 j
    rw [neg_add_cancel] at h
    have h2 : (0 : ℝ) ^ j = ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * (-1 : ℝ) ^ m := by
      rw [h]
      apply Finset.sum_congr rfl
      intro m _
      rw [one_pow]; ring
    have hrefl : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)
        = ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ k := by
      rw [← Finset.sum_range_reflect (fun k => (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)) (j + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      show (j.choose (j + 1 - 1 - k) : ℝ) * (-1 : ℝ) ^ (j - (j + 1 - 1 - k)) = _
      rw [show j + 1 - 1 - k = j - k by omega, Nat.sub_sub_self hkj, Nat.choose_symm hkj]
    rw [hrefl, h2]
  have step1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))
      = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1), F k i := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
  rw [step1]
  have step2 : ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1), F k i
      = ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F p.1 p.2 := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hsub : Finset.range (n - k + 1) ⊆ Finset.range (n + 1) := by
      intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    apply Finset.sum_subset hsub
    intro i hi hi'
    have hi1 : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi2 : n - k < i := by
      by_contra hcon
      push_neg at hcon
      exact hi' (Finset.mem_range.2 (by omega))
    have : (n - k).choose i = 0 := Nat.choose_eq_zero_of_lt hi2
    simp [hF, this]
  rw [step2]
  have step3 : ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F p.1 p.2
      = ∑ j ∈ Finset.range (2 * n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_range]
    omega
  rw [step3]
  have step4 : ∑ j ∈ Finset.range (2 * n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2
      = ∑ j ∈ Finset.range (n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2 := by
    have hsub : Finset.range (n + 1) ⊆ Finset.range (2 * n + 1) := by
      intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    refine (Finset.sum_subset hsub ?_).symm
    intro j hj hj'
    have hj1 : j ≤ 2 * n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hj2 : n < j := by
      by_contra hcon
      push_neg at hcon
      exact hj' (Finset.mem_range.2 (by omega))
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hk1, hi1⟩, hsum⟩ := hp
    have hkn : p.1 ≤ n := Nat.lt_succ_iff.1 hk1
    have hgt : n - p.1 < p.2 := by omega
    have : (n - p.1).choose p.2 = 0 := Nat.choose_eq_zero_of_lt hgt
    simp [hF, this]
  rw [step4]
  have step5 : ∀ j ∈ Finset.range (n + 1),
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2
      = ∑ k ∈ Finset.range (j + 1), F k (j - k) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hset : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun p => p.1 + p.2 = j) = Finset.HasAntidiagonal.antidiagonal j := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · intro h
        exact h.2
      · intro h
        refine ⟨⟨?_, ?_⟩, h⟩ <;> omega
    rw [hset]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k i => F k i) j
  rw [Finset.sum_congr rfl step5]
  have step6 : ∀ j ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (j + 1), F k (j - k) = a j * (n.choose j : ℝ) * (0 : ℝ) ^ j := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hterm : ∀ k ∈ Finset.range (j + 1),
        F k (j - k) = (a j * (n.choose j : ℝ)) * ((j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hcm : (n.choose k) * ((n - k).choose (j - k)) = (n.choose j) * (j.choose k) :=
        (Nat.choose_mul (n := n) (k := j) (s := k) hkj).symm
      have hsum : k + (j - k) = j := Nat.add_sub_cancel' hkj
      simp only [hF]
      rw [hsum]
      have hcast : ((n.choose k : ℝ) * ((n - k).choose (j - k) : ℝ)) = ((n.choose j : ℝ) * (j.choose k : ℝ)) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, hcm]
      calc (n.choose k : ℝ) * ((-1 : ℝ) ^ (j - k) * ((n - k).choose (j - k) : ℝ) * a j)
          = ((n.choose k : ℝ) * ((n - k).choose (j - k) : ℝ)) * ((-1 : ℝ) ^ (j - k) * a j) := by ring
        _ = ((n.choose j : ℝ) * (j.choose k : ℝ)) * ((-1 : ℝ) ^ (j - k) * a j) := by rw [hcast]
        _ = (a j * (n.choose j : ℝ)) * ((j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, key]
  rw [Finset.sum_congr rfl step6]
  have hsingle : ∑ j ∈ Finset.range (n + 1), a j * (n.choose j : ℝ) * (0 : ℝ) ^ j
      = a 0 * (n.choose 0 : ℝ) * (0 : ℝ) ^ 0 := by
    apply Finset.sum_eq_single 0
    · intro j _ hj0
      rw [zero_pow (Nat.pos_of_ne_zero hj0).ne']
      ring
    · simp
  rw [hsingle]
  simp

/-- The Hausdorff weights of the shifted sequence `k ↦ f (x + k)` sum to
`f x` (binomial inversion at `a := fun k => f (x + k)`). -/
theorem pw_weight_mass (f : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
      (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
        f (x + (k : ℝ) + (i : ℝ)))) = f x := by
  have h := mass_identity (fun k => f (x + (k : ℝ))) m
  simp only [Nat.cast_add, Nat.cast_zero, add_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine congrArg _ (Finset.sum_congr rfl (fun i _ => ?_))
  rw [show x + (k : ℝ) + (i : ℝ) = x + ((k : ℝ) + (i : ℝ)) by ring]

/-- Measure bookkeeping for the density-free Post–Widder pushforward:
for nonnegative weights `w` with total mass `M`, the pushforward
`σ′ = (−log)∗(γ.restrict (Ioi 0))` of the Hausdorff approximant measure
`γ = ∑ k, (w k).toNNReal • δ_{k/m}` satisfies `σ′ (Iio 0) = 0` and
`σ′ univ ≤ M.toNNReal`. In fact `σ′ univ = γ (Ioi 0)`, the total mass
minus the node-`0` weight `w 0`, which the `(Ioi 0)`-restriction kills. -/
theorem pw_bookkeeping (m : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (M : ℝ)
    (hmass : ∑ k ∈ Finset.range (m + 1), w k = M) :
    (Measure.map (fun u : ℝ => -Real.log u)
      ((∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
        (Set.Ioi 0))) (Set.Iio 0) = 0 ∧
    (Measure.map (fun u : ℝ => -Real.log u)
      ((∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
        (Set.Ioi 0))) Set.univ ≤ M.toNNReal := by
  have hlog_meas : Measurable (fun u : ℝ => -Real.log u) := Real.measurable_log.neg
  set γ : Measure ℝ := ∑ k ∈ Finset.range (m + 1), (w k).toNNReal •
    Measure.dirac ((k : ℝ) / m) with hγ_def
  have hnode_notmem : ∀ k ∈ Finset.range (m + 1), k = 0 →
      ((k : ℝ) / m) ∉ Set.Ioi 0 := by
    intro k _ hk0
    rw [hk0]
    simp
  have hnode_mem : ∀ k ∈ Finset.range (m + 1), k ≠ 0 →
      ((k : ℝ) / m) ∈ Set.Ioi 0 := by
    intro k hk_mem hk0
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_mem)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    exact Set.mem_Ioi.2 (div_pos hkpos hmpos)
  have hnode_le : ∀ k ∈ Finset.range (m + 1), (k : ℝ) / m ≤ 1 := by
    intro k hk_mem
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_mem)
    rcases eq_or_ne m 0 with rfl | hm0
    · have hk0 : k = 0 := by omega
      rw [hk0]; simp
    · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
      rw [div_le_iff₀ hmpos, one_mul]
      exact Nat.cast_le.2 hkm
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((w k).toNNReal • Measure.dirac ((k : ℝ) / m)) (Set.Ioi 0)
        = if k = 0 then 0 else (w k).toNNReal := by
    intro k hk_mem
    rw [MeasureTheory.Measure.smul_apply]
    by_cases hk0 : k = 0
    · rw [if_pos hk0, MeasureTheory.Measure.dirac_apply,
        Set.indicator_of_notMem (hnode_notmem k hk_mem hk0)]
      simp
    · rw [if_neg hk0, MeasureTheory.Measure.dirac_apply_of_mem (hnode_mem k hk_mem hk0)]
      simp
  have hγ_Ioi : γ (Set.Ioi 0)
      = ∑ k ∈ Finset.range m, ((w (k + 1)).toNNReal : ℝ≥0∞) := by
    have e1 : γ (Set.Ioi 0) = ∑ k ∈ Finset.range (m + 1),
        ((w k).toNNReal • Measure.dirac ((k : ℝ) / m)) (Set.Ioi 0) := by
      rw [hγ_def]
      exact MeasureTheory.Measure.finsetSum_apply _ _ _
    rw [e1, Finset.sum_congr rfl hterm, Finset.sum_range_succ']
    simp
  have hγ_mass : γ (Set.Ioi 0) ≤ M.toNNReal := by
    have hsum_toNNReal : (∑ k ∈ Finset.range (m + 1), w k).toNNReal
        = ∑ k ∈ Finset.range (m + 1), (w k).toNNReal :=
      Real.toNNReal_sum_of_nonneg (fun k _ => hw k)
    have e2 : (∑ k ∈ Finset.range (m + 1), ((w k).toNNReal : ℝ≥0∞))
        = γ (Set.Ioi 0) + ((w 0).toNNReal : ℝ≥0∞) := by
      rw [Finset.sum_range_succ', ← hγ_Ioi]
    rw [← hmass, hsum_toNNReal, ENNReal.ofNNReal_finsetSum, e2]
    exact le_self_add
  have hγ_pre : γ ((fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0 ∩ Set.Ioi 0) = 0 := by
    have e1 : γ ((fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0 ∩ Set.Ioi 0)
        = ∑ k ∈ Finset.range (m + 1), ((w k).toNNReal • Measure.dirac ((k : ℝ) / m))
            ((fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0 ∩ Set.Ioi 0) := by
      rw [hγ_def]
      exact MeasureTheory.Measure.finsetSum_apply _ _ _
    rw [e1]
    apply Finset.sum_eq_zero
    intro k hk_mem
    have hnotmem : (k : ℝ) / m ∉ (fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0 ∩ Set.Ioi 0 := by
      intro hmem
      have h1 : -Real.log ((k : ℝ) / m) < 0 := hmem.1
      have h2 : Real.log ((k : ℝ) / m) ≤ 0 :=
        Real.log_nonpos (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (hnode_le k hk_mem)
      linarith
    rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply,
      Set.indicator_of_notMem hnotmem]
    simp
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.Measure.map_apply hlog_meas measurableSet_Iio,
      MeasureTheory.Measure.restrict_apply (hlog_meas measurableSet_Iio)]
    exact hγ_pre
  · rw [MeasureTheory.Measure.map_apply hlog_meas MeasurableSet.univ, Set.preimage_univ,
      MeasureTheory.Measure.restrict_apply_univ]
    exact hγ_mass

end Kyprianou.Ch09

theorem solution :
  ∀ (f : ℝ → ℝ), StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ x : ℝ, 0 < x → ∀ m : ℕ,
      (Measure.map (fun u : ℝ => -Real.log u)
        ((∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
          (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + k + i))).toNNReal •
          Measure.dirac ((k : ℝ) / m)).restrict (Set.Ioi 0))) (Set.Iio 0) = 0 ∧
      (Measure.map (fun u : ℝ => -Real.log u)
        ((∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
          (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + k + i))).toNNReal •
          Measure.dirac ((k : ℝ) / m)).restrict (Set.Ioi 0))) Set.univ ≤ (f x).toNNReal := by
  intro f hf x hx m
  exact Kyprianou.Ch09.pw_bookkeeping m
    (fun k => (m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i *
      ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ))))
    (fun k => Kyprianou.Ch09.pw_weight_nonneg f hf x hx m k)
    (f x)
    (Kyprianou.Ch09.pw_weight_mass f x m)
