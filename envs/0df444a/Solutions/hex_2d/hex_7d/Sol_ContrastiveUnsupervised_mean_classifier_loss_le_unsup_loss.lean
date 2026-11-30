-- Prove2me | solution 1 for ContrastiveUnsupervised.mean_classifier_loss_le_unsup_loss
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:16:48.030965+00:00
-- url     : https://prove2.me/submissions/e8d55735-ef1e-41f4-a1d8-fcc000ef6a90

import Mathlib
import Definitions.hex_1a.hex_43.Def_ContrastiveUnsupervised_Basic

open MeasureTheory Filter Topology

universe u v

namespace ContrastiveUnsupervised

theorem _root_.solution {X : Type*} [MeasurableSpace X] {C : Type*}
    [Countable C] {d : ℕ} (D : C → Measure X) (ρ : C → ℝ) (hDρ : IsLatentClassModel D ρ)
    (hτ : collisionProb ρ < 1) (hinge : Bool) (f : X → Rep d) (R : ℝ) (hf : IsBoundedRep f R) :
    avgMeanSupLoss (stdLoss hinge) D ρ 1 f ≤
      (unsupLoss hinge D ρ 1 f - collisionProb ρ) / (1 - collisionProb ρ) := by
  classical
  letI : ∀ c, IsProbabilityMeasure (D c) := hDρ.1
  let e := (MeasurableEquiv.piUnique (fun _ : Fin 1 => X)).symm
  have hpi (μ : Measure X) [SigmaFinite μ] :
      Measure.pi (fun _ : Fin 1 => μ) = μ.map e :=
    ((measurePreserving_piUnique (fun _ : Fin 1 => μ)).symm _).map_eq.symm
  letI : SFinite (negMeasure D ρ) := by unfold negMeasure; infer_instance
  have hneg : Measure.pi (fun _ : Fin 1 => negMeasure D ρ) =
      Measure.sum (fun c => ENNReal.ofReal (ρ c) • Measure.pi (fun _ : Fin 1 => D c)) := by
    have hmap := ((measurePreserving_piUnique (fun _ : Fin 1 => negMeasure D ρ)).symm _).map_eq.symm
    change Measure.pi _ = _ at hmap
    rw [hmap]
    unfold negMeasure
    rw [Measure.map_sum (MeasurableEquiv.measurable _).aemeasurable]
    simp_rw [Measure.map_smul, hpi]
    rfl
  have hmixture : tupleMeasure D ρ 1 = Measure.sum (fun p : C × C =>
      ENNReal.ofReal (ρ p.1) • ENNReal.ofReal (ρ p.2) •
        classTupleMeasure D 1 p.1 (fun _ => p.2)) := by
    unfold tupleMeasure simMeasure
    rw [hneg, Measure.prod_sum]
    simp_rw [Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.map_sum MeasurableEquiv.prodAssoc.measurable.aemeasurable,
      Measure.map_smul, Measure.prodAssoc_prod]
    rfl
  have hmass : ∑' c, ENNReal.ofReal (ρ c) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hDρ.2.1 hDρ.2.2.summable, hDρ.2.2.tsum_eq]
    simp
  letI : IsProbabilityMeasure (negMeasure D ρ) := ⟨by
    simpa [negMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
  letI : IsProbabilityMeasure (simMeasure D ρ) := ⟨by
    simpa [simMeasure, Measure.sum_apply, Measure.smul_apply] using hmass⟩
  letI : IsProbabilityMeasure (tupleMeasure D ρ 1) := by
    unfold tupleMeasure
    exact Measure.isProbabilityMeasure_map MeasurableEquiv.prodAssoc.measurable.aemeasurable
  let φ : ℝ → ℝ := fun r => if hinge then max 0 (1 + -r) else Real.logb 2 (1 + Real.exp (-r))
  have hφ : Continuous φ := by
    cases hinge <;> simp [φ, Real.logb] <;> fun_prop (disch := intro x; positivity)
  let q := fun z : X × X × (Fin 1 → X) => contrastScores f z 0
  have hq : Measurable q := by
    have hm := hf.1
    dsimp [q, contrastScores]
    fun_prop
  have hloss (z : X × X × (Fin 1 → X)) :
      stdLoss hinge Finset.univ (contrastScores f z) = φ (q z) := by
    cases hinge <;> simp [stdLoss, hingeLoss, logisticLoss, Finset.univ_unique, φ, q]
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := ℝ) (a := -(2*R^2)) (b := 2*R^2)).exists_bound_of_continuousOn hφ.continuousOn
  have hi : Integrable (fun z => stdLoss hinge Finset.univ (contrastScores f z)) (tupleMeasure D ρ 1) := by
    simp_rw [hloss]
    apply Integrable.of_bound ((hφ.measurable.comp hq).aestronglyMeasurable) B
    apply ae_of_all
    intro z
    apply hB
    apply abs_le.mp
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hf.2 z.1)
      ((norm_sub_le _ _).trans (add_le_add (hf.2 _) (hf.2 _))) (norm_nonneg _)
      ((norm_nonneg _).trans (hf.2 z.1))).trans_eq (by ring))
  have hU : unsupLoss hinge D ρ 1 f = ∑' p : C × C,
      ρ p.1 * (ρ p.2 * condUnsupLoss hinge D 1 f p.1 (fun _ => p.2) Finset.univ) := by
    rw [hmixture] at hi
    unfold unsupLoss
    rw [hmixture, integral_sum_measure hi]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal (hDρ.2.1 _), smul_eq_mul, condUnsupLoss]
  apply (le_div_iff₀ (sub_pos.mpr hτ)).2
  have hsoft : ConvexOn ℝ Set.univ (fun x : ℝ => Real.log (1 + Real.exp (-x))) := by
    have hd (x : ℝ) : HasDerivAt (fun r : ℝ => Real.log (1 + Real.exp (-r)))
        (-Real.exp (-x) / (1 + Real.exp (-x))) x := by
      have h := (((hasDerivAt_id x).neg.exp).const_add 1).log (by positivity)
      convert h using 1 <;> simp <;> ring
    apply Monotone.convexOn_univ_of_deriv (fun x => (hd x).differentiableAt)
    intro x y hxy
    rw [(hd x).deriv, (hd y).deriv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  have hconv : ConvexOn ℝ Set.univ φ := by
    cases hinge
    · simpa [φ, Real.logb, div_eq_inv_mul] using hsoft.smul
        (inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    · refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      simp only [φ, if_true, smul_eq_mul]
      apply max_le
      · positivity
      · have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 (1 + -x)) ha)
              (mul_le_mul_of_nonneg_left (le_max_right 0 (1 + -y)) hb)
        linarith
  let m := fun a b => ∫ x, φ (inner ℝ (f x) (classMean D f a - classMean D f b)) ∂D a
  have hscore (v w u : Rep d) (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) (hu : ‖u‖ ≤ R) :
      inner ℝ v (w-u) ∈ Set.Icc (-(2*R^2)) (2*R^2) := by
    apply abs_le.mp
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hv
      ((norm_sub_le _ _).trans (add_le_add hw hu)) (norm_nonneg _)
      ((norm_nonneg _).trans hv)).trans_eq (by ring))
  have hmean (a : C) : ‖classMean D f a‖ ≤ R := by
    simpa [classMean] using norm_integral_le_of_norm_le_const (ae_of_all (D a) hf.2)
  have hm_int (a b : C) : Integrable (fun x => φ (inner ℝ (f x)
      (classMean D f a - classMean D f b))) (D a) := by
    have hmeas := hf.1
    apply Integrable.of_bound (hφ.measurable.comp (by fun_prop)).aestronglyMeasurable B
    exact ae_of_all _ fun x => hB _ (hscore _ _ _ (hf.2 x) (hmean a) (hmean b))
  have hcond (a b : C) : m a b ≤ condUnsupLoss hinge D 1 f a (fun _ => b) Finset.univ := by
    let ν := Measure.pi fun _ : Fin 1 => D b
    let μ := (D a).prod ν
    have hmeas := hf.1
    have hint : Integrable (fun z => φ (q z)) ((D a).prod μ) :=
      Integrable.of_bound (hφ.measurable.comp hq).aestronglyMeasurable B
        (ae_of_all _ fun z => hB _ (hscore _ _ _ (hf.2 _) (hf.2 _) (hf.2 _)))
    unfold condUnsupLoss
    simp_rw [hloss]
    change m a b ≤ ∫ z, φ (q z) ∂(D a).prod μ
    rw [integral_prod _ hint]
    apply integral_mono (hm_int a b) hint.integral_prod_left
    intro x
    let g := fun z : X × (Fin 1 → X) => q (x,z)
    have h1 : Integrable (fun z : X × (Fin 1 → X) => f z.1) μ :=
      Integrable.of_bound (hf.1.comp measurable_fst).aestronglyMeasurable R (ae_of_all _ fun _ => hf.2 _)
    have h2 : Integrable (fun z : X × (Fin 1 → X) => f (z.2 0)) μ :=
      Integrable.of_bound (hf.1.comp ((measurable_pi_apply 0).comp measurable_snd)).aestronglyMeasurable R
        (ae_of_all _ fun _ => hf.2 _)
    have hg : Integrable g μ := (h1.sub h2).const_inner (f x)
    have hv : ∫ z, f (z 0) ∂ν = classMean D f b := by
      unfold ν
      rw [hpi, integral_map_equiv]
      rfl
    have he : ∫ z, g z ∂μ = inner ℝ (f x) (classMean D f a - classMean D f b) := by
      change (∫ z, inner ℝ (f x) (f z.1 - f (z.2 0)) ∂μ) = _
      have hsub : Integrable (fun z : X × (Fin 1 → X) => f z.1 - f (z.2 0)) μ := h1.sub h2
      rw [integral_inner (𝕜 := ℝ) hsub (f x), integral_sub h1 h2]
      simp [μ, integral_fun_fst, integral_fun_snd (fun z : Fin 1 → X => f (z 0)), hv, classMean]
    have hgi : Integrable (φ ∘ g) μ := by
      apply Integrable.of_bound (hφ.comp_aestronglyMeasurable hg.aestronglyMeasurable) B
      exact ae_of_all _ fun z => hB _ (hscore _ _ _ (hf.2 x) (hf.2 _) (hf.2 _))
    simpa only [he] using hconv.map_integral_le hφ.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hg hgi
  let w := fun p : C × C => ρ p.1 * ρ p.2
  have hw : Summable w := hDρ.2.2.summable.mul_of_nonneg hDρ.2.2.summable hDρ.2.1 hDρ.2.1
  have hw0 (p) : 0 ≤ w p := mul_nonneg (hDρ.2.1 _) (hDρ.2.1 _)
  have hw1 : ∑' p, w p = 1 := by
    simpa [hDρ.2.2.tsum_eq] using (hDρ.2.2.summable.tsum_mul_tsum hDρ.2.2.summable hw).symm
  let diag := fun p : C × C => if p.1 = p.2 then w p else 0
  have hd : Summable diag := Summable.of_nonneg_of_le (fun p => by simp [diag]; split <;> simp [hw0])
    (fun p => by dsimp [diag]; split <;> simp [hw0]) hw
  have hdτ : ∑' p, diag p = collisionProb ρ := by
    rw [hd.tsum_prod]
    unfold collisionProb
    apply tsum_congr
    intro a
    simpa [diag, w, pow_two] using (tsum_eq_single a (f := fun b : C => diag (a,b))
      (fun b hb => by simp [diag, Ne.symm hb]))
  let t := fun p : C × C => w p * m p.1 p.2
  have ht : Summable t := by
    apply Summable.of_norm_bounded (hw.mul_right B)
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 p)]
    apply mul_le_mul_of_nonneg_left _ (hw0 p)
    simpa [m, ← Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (ae_of_all (D p.1) fun x => hB _ (hscore _ _ _ (hf.2 x) (hmean p.1) (hmean p.2)))
  have htU : ∑' p, t p ≤ unsupLoss hinge D ρ 1 f := by
    rw [hU]
    apply ht.tsum_le_tsum
    · intro p
      simpa [t,w,mul_assoc] using mul_le_mul_of_nonneg_left (hcond p.1 p.2) (hw0 p)
    · apply Summable.of_norm_bounded (hw.mul_right B)
      intro p
      simp only [← mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hDρ.2.1 _)]
      apply mul_le_mul_of_nonneg_left _ (hw0 p)
      unfold condUnsupLoss
      simp_rw [hloss]
      unfold classTupleMeasure
      simpa [← Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
        (ae_of_all ((D p.1).prod ((D p.1).prod (Measure.pi fun _ : Fin 1 => D p.2))) fun z =>
          hB (q z) (hscore _ _ _ (hf.2 _) (hf.2 _) (hf.2 _)))
  have hsame (a : C) : m a a = 1 := by
    cases hinge <;> norm_num [m, φ, Real.logb, Real.log_ne_zero_of_pos_of_ne_one]
  have hsingle (a : C) (v : C → ℝ) : stdLoss hinge {a} v = φ (v a) := by
    cases hinge <;> simp [stdLoss, logisticLoss, hingeLoss, φ]
  have htask (a b : C) (hab : a ≠ b) :
      meanSupLoss (stdLoss hinge) D {a,b} (uniformOn {a,b}) f = (m a b + m b a)/2 := by
    have herase : ({a,b} : Finset C).erase b = {a} := by
      rw [Finset.pair_comm]; simp [hab.symm]
    simp [herase, meanSupLoss, supLoss, uniformOn, hab, hab.symm, hsingle, m, inner_sub_right,
      real_inner_comm (f _)] <;> ring
  have hinj (c : Fin 2 → C) : Function.Injective c ↔ c 0 ≠ c 1 := by
    constructor
    · exact fun h => h.ne (by decide)
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (h hij).elim | exact (h hij.symm).elim
  let s := fun p : C × C => (t p + t p.swap)/2 - diag p
  have hden : (∑' c : Fin 2 → C, if Function.Injective c then tupleWeight ρ c else 0) =
      1 - collisionProb ρ := by
    rw [← hw1, ← hdτ, ← hw.tsum_sub hd, ← (finTwoArrowEquiv C).tsum_eq (fun p => w p - diag p)]
    apply tsum_congr
    intro c
    simp only [hinj, tupleWeight, Fin.prod_univ_two, w, diag, finTwoArrowEquiv_apply]
    by_cases h : c 0 = c 1 <;> simp [h]
  have hnum : (∑' c : Fin 2 → C, if Function.Injective c then tupleWeight ρ c *
      meanSupLoss (stdLoss hinge) D (Finset.univ.image c) (uniformOn (Finset.univ.image c)) f else 0)
      = ∑' p, s p := by
    rw [← (finTwoArrowEquiv C).tsum_eq s]
    apply tsum_congr
    intro c
    simp only [hinj, tupleWeight, Fin.prod_univ_two, Finset.univ_fin2, Finset.image_insert,
      Finset.image_singleton, s, t, diag, w, finTwoArrowEquiv_apply, Prod.swap]
    by_cases h : c 0 = c 1
    · simp [h, hsame] <;> ring
    · simp [h, htask _ _ h] <;> ring
  have hswap := (Equiv.prodComm C C).tsum_eq t
  have hts : Summable (fun p : C × C => t p.swap) := (Equiv.prodComm C C).summable_iff.mpr ht
  have hsum : ∑' p, s p = (∑' p, t p) - collisionProb ρ := by
    unfold s
    rw [((ht.add hts).div_const 2).tsum_sub hd, hdτ, tsum_div_const, ht.tsum_add hts]
    change ((∑' p, t p) + ∑' p, t ((Equiv.prodComm C C) p)) / 2 - _ = _
    rw [hswap]
    ring
  unfold avgMeanSupLoss
  rw [hnum, hden, div_mul_cancel₀ _ (sub_pos.mpr hτ).ne', hsum]
  linarith

end ContrastiveUnsupervised
