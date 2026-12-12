-- Prove2me | solution 1 for ExPostPrivacy.selected_prefix_density
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:14:39.705999+00:00
-- url     : https://prove2.me/submissions/ceea2f30-3e8b-467f-8fb2-81c5bfa4fa6f

import Definitions.hex_d3.hex_f0.Def_ExPostPrivacy_Certificate

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open ExPostPrivacy

theorem solution {X Y I R Z : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace R] [StandardBorelSpace R] [MeasurableSpace Z]
    (adj : X → X → Prop) (M : X → Measure (ℕ → Y)) (hm : ∀ x, IsProbabilityMeasure (M x))
    (ν : Measure Z) (hn : IsProbabilityMeasure ν)
    (n : I → ℕ) (A : X → I → Set ((ℕ → Y) × Z))
    (ha : ∀ x i, MeasurableSet (A x i))
    (hd : ∀ x, Pairwise (Function.onFun Disjoint (A x)))
    (hc : ∀ x i w v z, clip (n i) w = clip (n i) v → ((w,z) ∈ A x i ↔ (v,z) ∈ A x i))
    (e : I → (ℕ → Y) → ℝ) (he : ∀ i, Measurable (e i))
    (hp : ∀ x x', adj x x' → ∀ i w,
      ENNReal.ofReal (Real.exp (-e i w)) * ν {z | (w,z) ∈ A x i} ≤ ν {z | (w,z) ∈ A x' i})
    (emit : I → (ℕ → Y) → R) (hem : ∀ i, Measurable (emit i))
    (tag : R → I) (read : R → (ℕ → Y)) (ht : Measurable tag) (hr : Measurable read)
    (h₁ : ∀ i w, tag (emit i w) = i) (h₂ : ∀ i w, read (emit i w) = w)
    (L : X → Measure R) (hl : ∀ x S, MeasurableSet S →
      L x S = ((M x).prod ν) (⋃ i, {p | emit i (clip (n i) p.1) ∈ S} ∩ A x i)) :
    (∀ x, L x Set.univ ≤ 1) ∧ ∀ x x', adj x x' → ∀ᵐ y ∂L x,
      ENNReal.ofReal (Real.exp (-e (tag y) (read y))) *
        (prefixLaw M (n (tag y)) x').rnDeriv (prefixLaw M (n (tag y)) x) (read y) ≤
          (L x').rnDeriv (L x) y := by
  have htotal (x : X) : L x Set.univ ≤ 1 := by
    rw [hl _ _ MeasurableSet.univ]
    exact prob_le_one
  have hL (x : X) : IsFiniteMeasure (L x) := ⟨(htotal x).trans_lt ENNReal.one_lt_top⟩
  let p := fun (x : X) (i : I) (w : ℕ → Y) => ν {z | (w,z) ∈ A x i}
  have mp (x : X) (i : I) : Measurable (p x i) := measurable_measure_prodMk_left (ha x i)
  have mc (i : I) : Measurable (clip (Y := Y) (n i)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  let P := fun x i => prefixLaw M (n i) x
  have hP (x : X) (i : I) : IsProbabilityMeasure (P x i) :=
    Measure.isProbabilityMeasure_map (mc i).aemeasurable
  have decomp (x : X) : L x = Measure.sum (fun i =>
      ((P x i).withDensity (p x i)).map (emit i)) := by
    ext S hS
    rw [hl x S hS, Measure.sum_apply _ hS]
    let B := fun i => {z : (ℕ → Y) × Z | emit i (clip (n i) z.1) ∈ S} ∩ A x i
    have mb (i : I) : MeasurableSet (B i) :=
      (((hem i).comp ((mc i).comp measurable_fst)) hS).inter (ha x i)
    have db : Pairwise (Function.onFun Disjoint B) :=
      fun i j hn => (hd x hn).mono Set.inter_subset_right Set.inter_subset_right
    rw [measure_iUnion db mb]
    apply tsum_congr
    intro i
    rw [Measure.prod_apply (mb i), Measure.map_apply (hem i) hS,
      withDensity_apply _ ((hem i) hS), ← lintegral_indicator ((hem i) hS)]
    unfold P prefixLaw
    rw [lintegral_map ((mp x i).indicator ((hem i) hS)) (mc i)]
    apply lintegral_congr
    intro w
    have hpw : p x i (clip (n i) w) = p x i w := by
      apply congrArg ν
      ext z
      exact hc x i _ _ z (by funext j; simp [clip])
    by_cases hw : emit i (clip (n i) w) ∈ S
    · rw [Set.indicator_of_mem (show clip (n i) w ∈ emit i ⁻¹' S from hw), hpw]
      apply congrArg ν
      ext z
      simp [B,hw]
    · rw [Set.indicator_of_notMem (show clip (n i) w ∉ emit i ⁻¹' S from hw)]
      have : Prod.mk w ⁻¹' B i = ∅ := by ext z; simp [B,hw]
      rw [this,measure_empty]
  refine ⟨htotal, ?_⟩
  intro x x' hx
  let r := fun i => (P x' i).rnDeriv (P x i)
  let W := fun (i : I) (w : ℕ → Y) => ENNReal.ofReal (Real.exp (-e i w)) * r i w
  let F := fun y => W (tag y) (read y)
  have mW : Measurable (fun z : I × (ℕ → Y) => W z.1 z.2) :=
    measurable_from_prod_countable_right fun i =>
      (he i).neg.exp.ennreal_ofReal.mul (Measure.measurable_rnDeriv (P x' i) (P x i))
  have mF : Measurable F := mW.comp (ht.prodMk hr)
  have bound : (L x).withDensity F ≤ L x' := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [withDensity_apply _ hS, ← lintegral_indicator hS, decomp x, decomp x',
      lintegral_sum_measure, Measure.sum_apply _ hS]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [lintegral_map (mF.indicator hS) (hem i), lintegral_withDensity_eq_lintegral_mul _ (g := fun w => S.indicator F (emit i w))
        (mp x i) ((mF.indicator hS).comp (hem i)), Measure.map_apply (hem i) hS, withDensity_apply _ ((hem i) hS),
      ← lintegral_indicator ((hem i) hS)]
    have hi : (P x i).withDensity (r i) ≤ P x' i := Measure.withDensity_rnDeriv_le _ _
    apply le_trans _ (lintegral_mono' hi (le_refl ((emit i ⁻¹' S).indicator (p x' i))))
    rw [lintegral_withDensity_eq_lintegral_mul _ (f := r i) (Measure.measurable_rnDeriv _ _)
      ((mp x' i).indicator ((hem i) hS))]
    apply lintegral_mono
    intro w
    by_cases h : emit i w ∈ S
    · simp only [Pi.mul_apply, Set.indicator_of_mem h,
        Set.indicator_of_mem (show w ∈ emit i ⁻¹' S from h),F,W,h₁,h₂]
      rw [mul_comm (p x i w), mul_right_comm, mul_comm _ (r i w)]
      exact mul_le_mul_right (hp x x' hx i w) _
    · simp only [Pi.mul_apply, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show w ∉ emit i ⁻¹' S from h),mul_zero,le_refl]
  have : IsFiniteMeasure ((L x).withDensity F) := isFiniteMeasure_of_le _ bound
  have eq := Measure.rnDeriv_add' (L x' - (L x).withDensity F) ((L x).withDensity F) (L x)
  rw [Measure.sub_add_cancel_of_le bound] at eq
  filter_upwards [eq, Measure.rnDeriv_withDensity (L x) mF] with y hy hy'
  change F y ≤ _
  rw [hy,Pi.add_apply,hy']
  exact le_add_self

