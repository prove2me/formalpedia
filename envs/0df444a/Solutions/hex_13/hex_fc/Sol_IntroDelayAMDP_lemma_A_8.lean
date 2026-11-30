-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:37.533133+00:00
-- url     : https://prove2.me/submissions/0ca00818-dff7-48ec-b807-fd8eb3779ac8

import Mathlib
open MeasureTheory Finset

namespace A8aux



lemma abs_prod_le {ι : Type*} [Fintype ι] (s : Finset ι) (f : ι → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (h : ∀ i ∈ s, |f i| ≤ B) : |∏ i ∈ s, f i| ≤ B ^ Fintype.card ι := by
  rw [Finset.abs_prod]
  calc ∏ i ∈ s, |f i| ≤ ∏ _i ∈ s, B := Finset.prod_le_prod (fun i _ => abs_nonneg _) h
    _ = B ^ s.card := prod_const B
    _ ≤ B ^ Fintype.card ι := pow_le_pow_right₀ hB (card_le_univ s)

lemma integral_mul_condExp_eq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : MeasurableSpace Ω} (hg : g ≤ m0) {Z f : Ω → ℝ}
    (hZ : StronglyMeasurable[g] Z) (hZf : Integrable (Z * f) μ) (hf : Integrable f μ) :
    ∫ ω, Z ω * f ω ∂μ = ∫ ω, Z ω * (μ[f|g]) ω ∂μ := by
  calc ∫ ω, Z ω * f ω ∂μ = ∫ ω, (Z * f) ω ∂μ := rfl
    _ = ∫ ω, (μ[Z * f|g]) ω ∂μ := (integral_condExp hg).symm
    _ = ∫ ω, (Z * μ[f|g]) ω ∂μ := integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hZ hZf hf)
    _ = _ := rfl

lemma prod_expand {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (a u v Ψ : ι → R) :
    ∏ i, (a i * (u i * (1 - Ψ i) + v i * Ψ i) + (1 - a i)) =
    ∑ t ∈ (univ : Finset ι).powerset, ∑ s ∈ t.powerset,
      ((∏ i ∈ univ \ t, (1 - a i)) * (∏ i ∈ s, v i) * (∏ i ∈ t \ s, u i)) *
      ((∏ i ∈ t, a i) * ∏ i ∈ t, (if i ∈ s then Ψ i else 1 - Ψ i)) := by
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib]
  have : ∏ i ∈ t, (u i * (1 - Ψ i) + v i * Ψ i) =
      ∑ s ∈ t.powerset, (∏ i ∈ s, v i * Ψ i) * ∏ i ∈ t \ s, u i * (1 - Ψ i) := by
    rw [← prod_add]; apply prod_congr rfl; intros; ring
  rw [this, mul_sum, sum_mul]
  apply sum_congr rfl
  intro s hs
  have hst : s ⊆ t := mem_powerset.1 hs
  rw [prod_ite, prod_mul_distrib, prod_mul_distrib]
  have h1 : t.filter (fun i => i ∈ s) = s := by
    ext i; simp only [mem_filter]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨hst h, h⟩
  have h2 : t.filter (fun i => i ∉ s) = t \ s := by
    ext i; simp [mem_filter, mem_sdiff]
  rw [h1, h2]
  ring


open Classical in
lemma prod_ind_eq {Ω ι : Type*} (att : ι → Set Ω) (t s : Finset ι) (Ψ : ι → Ω → ℝ) (ω : Ω) :
    (∏ i ∈ t, (if ω ∈ att i then (1:ℝ) else 0)) * ∏ i ∈ t, (if i ∈ s then Ψ i ω else 1 - Ψ i ω) =
    (⋂ i ∈ t, att i).indicator
      (fun ω => ∏ i ∈ t, if decide (i ∈ s) = true then Ψ i ω else 1 - Ψ i ω) ω := by
  by_cases h : ω ∈ ⋂ i ∈ t, att i
  · rw [Set.indicator_of_mem h]
    have h' : ∀ i ∈ t, ω ∈ att i := by simpa [Set.mem_iInter] using h
    rw [prod_congr rfl (fun i hi => if_pos (h' i hi)), prod_const_one, one_mul]
    simp
  · rw [Set.indicator_of_notMem h]
    have : ∃ i ∈ t, ω ∉ att i := by
      by_contra hc; push Not at hc; exact h (by simpa [Set.mem_iInter] using hc)
    obtain ⟨i, hi, hni⟩ := this
    rw [prod_eq_zero hi (if_neg hni), zero_mul]

open Classical in
lemma expand_integral {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m g : MeasurableSpace Ω} (hmg : m ≤ g) (hg : g ≤ m0)
    (att : ι → Set Ω) (hatt : ∀ i, MeasurableSet[m] (att i))
    (I q : ι → Ω → ℝ) (hIm : ∀ i, Measurable[m0] (I i)) (hqm : ∀ i, Measurable[m0] (q i))
    (hI : ∀ i ω, 0 ≤ I i ω ∧ I i ω ≤ 1) (hq : ∀ i ω, 0 ≤ q i ω ∧ q i ω ≤ 1)
    (hind : ∀ (J : Finset ι) (b : ι → Bool),
      μ[(⋂ i ∈ J, att i).indicator (fun ω => ∏ i ∈ J, if b i = true then I i ω else 1 - I i ω) | g]
        =ᵐ[μ] (⋂ i ∈ J, att i).indicator (fun ω => ∏ i ∈ J, if b i = true then q i ω else 1 - q i ω))
    (u v : ι → Ω → ℝ) (hu : ∀ i, Measurable[m] (u i)) (hv : ∀ i, Measurable[m] (v i))
    (W : Ω → ℝ) (hW : Measurable[m] W) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ ω, |W ω| ≤ B ∧ ∀ i, |u i ω| ≤ B ∧ |v i ω| ≤ B) :
    ∫ ω, W ω * ∏ i, (if ω ∈ att i then u i ω * (1 - I i ω) + v i ω * I i ω else 1) ∂μ =
    ∫ ω, W ω * ∏ i, (if ω ∈ att i then u i ω * (1 - q i ω) + v i ω * q i ω else 1) ∂μ := by
  have hm0 : m ≤ m0 := hmg.trans hg
  set a : ι → Ω → ℝ := fun i ω => if ω ∈ att i then (1:ℝ) else 0 with ha_def
  set Z : Finset ι → Finset ι → Ω → ℝ := fun t s ω =>
    W ω * ((∏ i ∈ univ \ t, (1 - a i ω)) * (∏ i ∈ s, v i ω) * (∏ i ∈ t \ s, u i ω)) with hZ_def
  set G : (ι → Ω → ℝ) → Finset ι → Finset ι → Ω → ℝ := fun Ψ t s ω =>
    (⋂ i ∈ t, att i).indicator
      (fun ω => ∏ i ∈ t, if decide (i ∈ s) = true then Ψ i ω else 1 - Ψ i ω) ω with hG_def
  have hrepr : ∀ Ψ : ι → Ω → ℝ, ∀ ω,
      W ω * ∏ i, (if ω ∈ att i then u i ω * (1 - Ψ i ω) + v i ω * Ψ i ω else 1) =
      ∑ t ∈ (univ : Finset ι).powerset, ∑ s ∈ t.powerset, Z t s ω * G Ψ t s ω := by
    intro Ψ ω
    have : ∏ i, (if ω ∈ att i then u i ω * (1 - Ψ i ω) + v i ω * Ψ i ω else 1) =
        ∏ i, (a i ω * (u i ω * (1 - Ψ i ω) + v i ω * Ψ i ω) + (1 - a i ω)) := by
      apply prod_congr rfl; intro i _; simp only [ha_def]; split_ifs <;> ring
    rw [this, prod_expand, mul_sum]
    apply sum_congr rfl; intro t _
    rw [mul_sum]; apply sum_congr rfl; intro s _
    simp only [hZ_def, hG_def]
    rw [← prod_ind_eq att t s Ψ ω]
    simp only [ha_def]; ring
  -- measurability
  have hameas : ∀ i, Measurable[m] (a i) := by
    intro i
    have : a i = (att i).indicator (fun _ => (1:ℝ)) := by
      funext ω; simp only [ha_def, Set.indicator_apply]
    rw [this]; exact measurable_const.indicator (hatt i)
  have hZm : ∀ t s, Measurable[m] (Z t s) := by
    intro t s
    refine hW.mul (((Finset.measurable_prod _ (fun i _ => (measurable_const.sub (hameas i)))).mul
      (Finset.measurable_prod _ (fun i _ => hv i))).mul (Finset.measurable_prod _ (fun i _ => hu i)))
  have hGm : ∀ Ψ : ι → Ω → ℝ, (∀ i, Measurable[m0] (Ψ i)) → ∀ t s, Measurable[m0] (G Ψ t s) := by
    intro Ψ hΨ t s
    refine Measurable.indicator ?_ ?_
    · exact Finset.measurable_prod _ (fun i _ => Measurable.ite (MeasurableSet.const _)
        (hΨ i) (measurable_const.sub (hΨ i)))
    · exact Finset.measurableSet_biInter t (fun i _ => hm0 _ (hatt i))
  have hGb : ∀ Ψ : ι → Ω → ℝ, (∀ i ω, 0 ≤ Ψ i ω ∧ Ψ i ω ≤ 1) → ∀ t s ω, |G Ψ t s ω| ≤ 1 := by
    intro Ψ hΨ t s ω
    simp only [hG_def, Set.indicator_apply]
    split_ifs
    · rw [Finset.abs_prod]
      apply Finset.prod_le_one (fun i _ => abs_nonneg _)
      intro i _
      have := hΨ i ω
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · simp
  have hZb : ∀ t s ω, |Z t s ω| ≤ B * (B ^ Fintype.card ι * B ^ Fintype.card ι * B ^ Fintype.card ι) := by
    intro t s ω
    simp only [hZ_def, abs_mul]
    have hB0 : 0 ≤ B := by linarith
    gcongr
    · exact (hB ω).1
    · exact abs_prod_le _ _ B hB1 (fun i _ => by
        simp only [ha_def]; split_ifs <;> simp <;> linarith)
    · exact abs_prod_le _ _ B hB1 (fun i _ => ((hB ω).2 i).2)
    · exact abs_prod_le _ _ B hB1 (fun i _ => ((hB ω).2 i).1)
  have hint : ∀ Ψ : ι → Ω → ℝ, (∀ i, Measurable[m0] (Ψ i)) → (∀ i ω, 0 ≤ Ψ i ω ∧ Ψ i ω ≤ 1) →
      ∀ t s, Integrable (fun ω => Z t s ω * G Ψ t s ω) μ := by
    intro Ψ hΨm hΨ t s
    refine Integrable.of_bound (((hZm t s).mono hm0 le_rfl).mul (hGm Ψ hΨm t s)).aestronglyMeasurable
      (B * (B ^ Fintype.card ι * B ^ Fintype.card ι * B ^ Fintype.card ι)) (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs, abs_mul]
    calc |Z t s ω| * |G Ψ t s ω| ≤ _ * 1 :=
          mul_le_mul (hZb t s ω) (hGb Ψ hΨ t s ω) (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hstep : ∀ t s, ∫ ω, Z t s ω * G I t s ω ∂μ = ∫ ω, Z t s ω * G q t s ω ∂μ := by
    intro t s
    have hGI : Integrable (G I t s) μ :=
      Integrable.of_bound (hGm I hIm t s).aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hGb I hI t s ω))
    rw [integral_mul_condExp_eq hg (((hZm t s).mono hmg le_rfl).stronglyMeasurable)
      (hint I hIm hI t s) hGI]
    apply integral_congr_ae
    filter_upwards [hind t (fun i => decide (i ∈ s))] with ω hω
    simp only [hG_def]
    rw [hω]
  calc ∫ ω, W ω * ∏ i, (if ω ∈ att i then u i ω * (1 - I i ω) + v i ω * I i ω else 1) ∂μ
      = ∫ ω, ∑ t ∈ (univ : Finset ι).powerset, ∑ s ∈ t.powerset, Z t s ω * G I t s ω ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall (hrepr I))
    _ = ∑ t ∈ (univ : Finset ι).powerset, ∑ s ∈ t.powerset, ∫ ω, Z t s ω * G I t s ω ∂μ := by
        rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ (fun s _ => hint I hIm hI t s))]
        apply sum_congr rfl; intro t _
        rw [integral_finsetSum _ (fun s _ => hint I hIm hI t s)]
    _ = ∑ t ∈ (univ : Finset ι).powerset, ∑ s ∈ t.powerset, ∫ ω, Z t s ω * G q t s ω ∂μ := by
        simp_rw [hstep]
    _ = ∫ ω, ∑ t ∈ (univ : Finset ι).powerset, ∑ s ∈ t.powerset, Z t s ω * G q t s ω ∂μ := by
        rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ (fun s _ => hint q hqm hq t s))]
        apply sum_congr rfl; intro t _
        rw [integral_finsetSum _ (fun s _ => hint q hqm hq t s)]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun ω => (hrepr q ω).symm))




lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-x) := Real.exp_pos _
  have h4 : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by nlinarith [sq_nonneg (x^2)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt h3), mul_nonneg h3.le (sq_nonneg x)]

lemma term_i_le {lc p ε N y : ℝ} (hlc : 0 ≤ lc) (hp : 0 < p) (hε : 0 ≤ ε ∧ ε ≤ 1 / 2)
    (hN : 0 ≤ N) (hcb : (1 + N) * lc ≤ ε * p)
    (hy0 : 0 ≤ y) (hyx : y ≤ lc / ((1 - ε) * p))
    (hyx2 : lc / ((1 - ε) * p) - (lc / ((1 - ε) * p)) ^ 2 / 2 ≤ y) :
    lc - p * y + N / 2 * p * y ^ 2 ≤ 0 := by
  set x := lc / ((1 - ε) * p) with hx
  have h1ε : 0 < 1 - ε := by linarith
  have hpx : p * x * (1 - ε) = lc := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by positivity
  -- (1+N) p x^2 ≤ 2 ε p x
  have key : (1 + N) * (p * x ^ 2) ≤ 2 * ε * p * x := by
    have : (1 + N) * (p * x ^ 2) * (1 - ε) = (1 + N) * lc * x := by rw [← hpx]; ring
    have h2 : (1 + N) * lc * x ≤ ε * p * x := mul_le_mul_of_nonneg_right hcb hx0
    have h3 : (1 + N) * (p * x ^ 2) * (1 - ε) ≤ ε * p * x := by linarith
    have h4 : 0 ≤ (1 + N) * (p * x ^ 2) := by positivity
    nlinarith
  have hy2 : y ^ 2 ≤ x ^ 2 := by nlinarith
  have hpy : -(p * y) ≤ -(p * (x - x ^ 2 / 2)) := by nlinarith
  have hpy2 : N / 2 * p * y ^ 2 ≤ N / 2 * p * x ^ 2 := by
    have : 0 ≤ N / 2 * p := by positivity
    nlinarith
  nlinarith

open Classical in
lemma pointwise_i {ι : Type*} [Fintype ι] (inA : ι → Prop) (lc p ε αb : ι → ℝ) (γ N : ℝ)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hN : 0 ≤ N) (hlc : ∀ i, 0 ≤ lc i) (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1/2) (hcb : ∀ i, (1 + N) * lc i ≤ ε i * p i)
    (hα : ∀ i, 0 ≤ αb i ∧ αb i ≤ 1)
    (hcard : ((univ.filter (fun i => inA i ∧ 0 < αb i)).card : ℝ) ≤ N) :
    ∏ i, (if inA i then Real.exp (lc i) *
        (1 - (γ + (1 - γ) * αb i) * (1 - Real.exp (-(lc i / ((1 - ε i) * p i))))) else 1) ≤
      1 - Real.exp (∑ i, if inA i then lc i - γ * (1 - Real.exp (-(lc i / ((1 - ε i) * p i)))) else 0) *
        ∑ i, ((1 - Real.exp (-(lc i / ((1 - ε i) * p i)))) -
              N / 2 * (1 - Real.exp (-(lc i / ((1 - ε i) * p i)))) ^ 2) *
          ((if inA i then γ + (1 - γ) * αb i else 0) - (if inA i then p i else 0)) := by
  set q : ι → ℝ := fun i => γ + (1 - γ) * αb i with hq_def
  set x : ι → ℝ := fun i => lc i / ((1 - ε i) * p i) with hx_def
  set y : ι → ℝ := fun i => 1 - Real.exp (-(x i)) with hy_def
  show ∏ i, (if inA i then Real.exp (lc i) * (1 - q i * y i) else 1) ≤
      1 - Real.exp (∑ i, if inA i then lc i - γ * y i else 0) *
        ∑ i, (y i - N / 2 * y i ^ 2) * ((if inA i then q i else 0) - (if inA i then p i else 0))
  have hx0 : ∀ i, 0 ≤ x i := fun i => by
    have := hε i; have := hp i; simp only [hx_def]; apply div_nonneg (hlc i); nlinarith
  have hy0 : ∀ i, 0 ≤ y i := fun i => by
    simp only [hy_def]; have := Real.exp_le_one_iff.2 (neg_nonpos.2 (hx0 i)); linarith
  have hy1 : ∀ i, y i ≤ 1 := fun i => by simp only [hy_def]; linarith [Real.exp_pos (-(x i))]
  have hyx : ∀ i, y i ≤ x i := fun i => by
    simp only [hy_def]; linarith [Real.add_one_le_exp (-(x i))]
  have hyx2 : ∀ i, x i - x i ^ 2 / 2 ≤ y i := fun i => by
    simp only [hy_def]; linarith [exp_neg_le_quad (hx0 i)]
  have hq0 : ∀ i, 0 ≤ q i := fun i => by simp only [hq_def]; nlinarith [hα i]
  have hq1 : ∀ i, q i ≤ 1 := fun i => by simp only [hq_def]; nlinarith [hα i]
  set A := ∑ i, (if inA i then lc i - γ * y i else 0) with hA
  set Zf := ∑ i, (if inA i then (q i - γ) * y i else 0) with hZf
  set Zp := ∑ i, (if inA i then (p i - γ) * y i else 0) with hZp
  set Y2 := ∑ i, (if inA i then αb i * y i ^ 2 else 0) with hY2
  set Yp := ∑ i, (if inA i then p i * y i ^ 2 else 0) with hYp
  set D1 := ∑ i, y i * ((if inA i then q i else 0) - (if inA i then p i else 0)) with hD1
  set D2 := ∑ i, y i ^ 2 * ((if inA i then q i else 0) - (if inA i then p i else 0)) with hD2
  have hT : ∑ i, (y i - N / 2 * y i ^ 2) * ((if inA i then q i else 0) - (if inA i then p i else 0))
      = D1 - N / 2 * D2 := by
    rw [hD1, hD2, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intros; ring
  rw [hT]
  -- (a)
  have ha : ∏ i, (if inA i then Real.exp (lc i) * (1 - q i * y i) else 1) ≤ Real.exp (A - Zf) := by
    have hsum : A - Zf = ∑ i, (if inA i then lc i - q i * y i else 0) := by
      rw [hA, hZf, ← sum_sub_distrib]; apply sum_congr rfl; intro i _; split_ifs <;> ring
    rw [hsum, Real.exp_sum]
    apply prod_le_prod
    · intro i _; split_ifs
      · apply mul_nonneg (Real.exp_pos _).le; nlinarith [hq1 i, hy1 i, hq0 i, hy0 i]
      · exact zero_le_one
    · intro i _; split_ifs
      · rw [show lc i - q i * y i = lc i + -(q i * y i) by ring, Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (-(q i * y i))]
      · simp
  have hZf0 : 0 ≤ Zf := sum_nonneg (fun i _ => by
    split_ifs
    · apply mul_nonneg _ (hy0 i); simp only [hq_def]; nlinarith [hα i]
    · exact le_refl _)
  -- (c) Cauchy-Schwarz
  have hc : Zf ^ 2 ≤ N * Y2 := by
    set F := univ.filter (fun i => inA i ∧ 0 < αb i) with hF
    have h1 : Zf = ∑ i ∈ F, (1 - γ) * αb i * y i := by
      rw [hF, sum_filter, hZf]; apply sum_congr rfl; intro i _
      by_cases h : inA i
      · by_cases h' : 0 < αb i
        · rw [if_pos h, if_pos ⟨h, h'⟩]; simp only [hq_def]; ring
        · rw [if_pos h, if_neg (fun hh => h' hh.2)]
          have : αb i = 0 := le_antisymm (not_lt.1 h') (hα i).1
          simp only [hq_def, this]; ring
      · rw [if_neg h, if_neg (fun hh => h hh.1)]
    have h2 : (∑ i ∈ F, (1 - γ) * αb i * y i) ^ 2 ≤ F.card * ∑ i ∈ F, ((1 - γ) * αb i * y i) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h3 : ∑ i ∈ F, ((1 - γ) * αb i * y i) ^ 2 ≤ ∑ i ∈ F, αb i * y i ^ 2 := by
      apply sum_le_sum; intro i _
      have := hα i
      have hg2 : (1 - γ) ^ 2 ≤ 1 := by nlinarith
      have ha2 : αb i ^ 2 ≤ αb i := by nlinarith
      have : ((1 - γ) * αb i * y i) ^ 2 = (1 - γ) ^ 2 * αb i ^ 2 * y i ^ 2 := by ring
      rw [this]
      have hy2 := sq_nonneg (y i)
      calc (1 - γ) ^ 2 * αb i ^ 2 * y i ^ 2 ≤ 1 * αb i ^ 2 * y i ^ 2 := by gcongr
        _ ≤ 1 * αb i * y i ^ 2 := by gcongr
        _ = _ := by ring
    have h4 : ∑ i ∈ F, αb i * y i ^ 2 ≤ Y2 := by
      rw [hF, sum_filter, hY2]; apply sum_le_sum; intro i _
      split_ifs with h h'
      · exact le_refl _
      · exact absurd h.1 h'
      · exact mul_nonneg (hα i).1 (sq_nonneg _)
      · exact le_refl _
    have h5 : 0 ≤ ∑ i ∈ F, ((1 - γ) * αb i * y i) ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
    rw [h1]
    calc _ ≤ (F.card : ℝ) * ∑ i ∈ F, ((1 - γ) * αb i * y i) ^ 2 := h2
      _ ≤ N * ∑ i ∈ F, ((1 - γ) * αb i * y i) ^ 2 := mul_le_mul_of_nonneg_right hcard h5
      _ ≤ N * Y2 := mul_le_mul_of_nonneg_left (h3.trans h4) hN
  -- (d), (e)
  have hd : Y2 ≤ Yp + D2 := by
    rw [hY2, hYp, hD2, ← sum_add_distrib]; apply sum_le_sum; intro i _
    split_ifs
    · have : αb i ≤ q i := by simp only [hq_def]; nlinarith [hα i]
      nlinarith [sq_nonneg (y i)]
    · simp
  have he : Zf = Zp + D1 := by
    rw [hZf, hZp, hD1, ← sum_add_distrib]; apply sum_congr rfl; intro i _
    split_ifs <;> ring
  -- (f)
  have hf : Real.exp A * (1 - Zp + N / 2 * Yp) ≤ 1 := by
    have h1 : 1 - Zp + N / 2 * Yp ≤ Real.exp (-Zp + N / 2 * Yp) := by
      linarith [Real.add_one_le_exp (-Zp + N / 2 * Yp)]
    have h2 : A + (-Zp + N / 2 * Yp) =
        ∑ i, (if inA i then lc i - p i * y i + N / 2 * p i * y i ^ 2 else 0) := by
      rw [hA, hZp, hYp, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro i _; split_ifs <;> ring
    have h3 : ∑ i, (if inA i then lc i - p i * y i + N / 2 * p i * y i ^ 2 else 0) ≤ 0 := by
      apply sum_nonpos; intro i _; split_ifs
      · exact term_i_le (hlc i) (hp i).1 (hε i) hN (hcb i) (hy0 i) (hyx i) (hyx2 i)
      · exact le_refl _
    calc Real.exp A * (1 - Zp + N / 2 * Yp) ≤ Real.exp A * Real.exp (-Zp + N / 2 * Yp) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (A + (-Zp + N / 2 * Yp)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 (h2 ▸ h3)
      _ = 1 := Real.exp_zero
  have hb : Real.exp (A - Zf) ≤ Real.exp A * (1 - Zf + Zf ^ 2 / 2) := by
    rw [show A - Zf = A + -Zf by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_neg_le_quad hZf0) (Real.exp_pos _).le
  have hEA := Real.exp_pos A
  calc _ ≤ Real.exp (A - Zf) := ha
    _ ≤ Real.exp A * (1 - Zf + Zf ^ 2 / 2) := hb
    _ ≤ Real.exp A * (1 - Zp + N / 2 * Yp) - Real.exp A * (D1 - N / 2 * D2) := by
        rw [← mul_sub]; apply mul_le_mul_of_nonneg_left _ hEA.le
        nlinarith
    _ ≤ 1 - Real.exp A * (D1 - N / 2 * D2) := by linarith




lemma exp_le_quad {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp t ≤ 1 + t + t ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_le] at this; linarith [this.2]

lemma term_ii_le {lc p ε N z : ℝ} (hlc : 0 ≤ lc) (hp : 0 < p) (hε : 0 ≤ ε ∧ ε ≤ 1 / 2)
    (hN : 0 ≤ N) (hcb : (1 + 4 * N) * lc ≤ ε * p)
    (hz0 : 0 ≤ z) (hz : z ≤ lc / ((1 + ε) * p) + (lc / ((1 + ε) * p)) ^ 2)
    (hz2 : z ≤ 2 * (lc / ((1 + ε) * p))) :
    -lc + p * z + N * p * z ^ 2 ≤ 0 := by
  set x := lc / ((1 + ε) * p) with hx
  have h1ε : 0 < 1 + ε := by linarith
  have hpx : p * x * (1 + ε) = lc := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by positivity
  have key : (1 + 4 * N) * (p * x ^ 2) * (1 + ε) ≤ ε * p * x := by
    have : (1 + 4 * N) * (p * x ^ 2) * (1 + ε) = (1 + 4 * N) * lc * x := by rw [← hpx]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hcb hx0
  have hz2' : z ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have h1 : p * z ≤ p * (x + x ^ 2) := mul_le_mul_of_nonneg_left hz hp.le
  have h2 : N * p * z ^ 2 ≤ N * p * (4 * x ^ 2) := by
    have : 0 ≤ N * p := by positivity
    exact mul_le_mul_of_nonneg_left hz2' this
  -- -lc + p x + (1+4N) p x^2 ≤ 0
  have h3 : -lc + p * x + (1 + 4 * N) * (p * x ^ 2) ≤ 0 := by
    have e1 : -lc + p * x = -(ε * (p * x)) := by rw [← hpx]; ring
    have h4 : (1 + 4 * N) * (p * x ^ 2) ≤ ε * (p * x) := by
      have h5 : 0 ≤ (1 + 4 * N) * (p * x ^ 2) * ε := mul_nonneg (by positivity) hε.1
      nlinarith
    linarith
  nlinarith

open Classical in
lemma pointwise_ii {ι : Type*} [Fintype ι] (inA : ι → Prop) (lc p ε αb : ι → ℝ) (γ N : ℝ)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hN : 0 ≤ N) (hlc : ∀ i, 0 ≤ lc i) (hp : ∀ i, 0 < p i)
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1/2) (hcb : ∀ i, (1 + 4 * N) * lc i ≤ ε i * p i)
    (hα : ∀ i, 0 ≤ αb i ∧ αb i ≤ 1)
    (hcard : ((univ.filter (fun i => inA i ∧ 0 < αb i)).card : ℝ) ≤ N) :
    ∏ i, (if inA i then Real.exp (-lc i) *
        (1 + (γ + (1 - γ) * αb i) * (Real.exp (lc i / ((1 + ε i) * p i)) - 1)) else 1) ≤
      1 + Real.exp (∑ i, if inA i then -lc i + γ * (Real.exp (lc i / ((1 + ε i) * p i)) - 1) else 0) *
        ∑ i, ((Real.exp (lc i / ((1 + ε i) * p i)) - 1) +
              N * (Real.exp (lc i / ((1 + ε i) * p i)) - 1) ^ 2) *
          ((if inA i then γ + (1 - γ) * αb i else 0) - (if inA i then p i else 0)) := by
  set q : ι → ℝ := fun i => γ + (1 - γ) * αb i with hq_def
  set x : ι → ℝ := fun i => lc i / ((1 + ε i) * p i) with hx_def
  set z : ι → ℝ := fun i => Real.exp (x i) - 1 with hz_def
  show ∏ i, (if inA i then Real.exp (-lc i) * (1 + q i * z i) else 1) ≤
      1 + Real.exp (∑ i, if inA i then -lc i + γ * z i else 0) *
        ∑ i, (z i + N * z i ^ 2) * ((if inA i then q i else 0) - (if inA i then p i else 0))
  have hx0 : ∀ i, 0 ≤ x i := fun i => by
    have := hε i; have := hp i; simp only [hx_def]; apply div_nonneg (hlc i); nlinarith
  have hxb : ∀ i, x i * (1 + 4 * N) ≤ 1 / 2 := fun i => by
    have := hε i; have := hp i; have := hcb i; have := hlc i
    simp only [hx_def]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
    nlinarith
  have hx1 : ∀ i, x i ≤ 1 / 2 := fun i => by nlinarith [hxb i, hx0 i]
  have hz0 : ∀ i, 0 ≤ z i := fun i => by
    simp only [hz_def]; linarith [Real.one_le_exp (hx0 i)]
  have hzq : ∀ i, z i ≤ x i + x i ^ 2 := fun i => by
    simp only [hz_def]; linarith [exp_le_quad (hx0 i) (by linarith [hx1 i])]
  have hz2 : ∀ i, z i ≤ 2 * x i := fun i => by nlinarith [hzq i, hx1 i, hx0 i]
  have hq0 : ∀ i, 0 ≤ q i := fun i => by simp only [hq_def]; nlinarith [hα i]
  set B := ∑ i, (if inA i then -lc i + γ * z i else 0) with hB
  set Zf := ∑ i, (if inA i then (q i - γ) * z i else 0) with hZf
  set Zp := ∑ i, (if inA i then (p i - γ) * z i else 0) with hZp
  set Y2 := ∑ i, (if inA i then αb i * z i ^ 2 else 0) with hY2
  set Yp := ∑ i, (if inA i then p i * z i ^ 2 else 0) with hYp
  set D1 := ∑ i, z i * ((if inA i then q i else 0) - (if inA i then p i else 0)) with hD1
  set D2 := ∑ i, z i ^ 2 * ((if inA i then q i else 0) - (if inA i then p i else 0)) with hD2
  have hT : ∑ i, (z i + N * z i ^ 2) * ((if inA i then q i else 0) - (if inA i then p i else 0))
      = D1 + N * D2 := by
    rw [hD1, hD2, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intros; ring
  rw [hT]
  have ha : ∏ i, (if inA i then Real.exp (-lc i) * (1 + q i * z i) else 1) ≤ Real.exp (B + Zf) := by
    have hsum : B + Zf = ∑ i, (if inA i then -lc i + q i * z i else 0) := by
      rw [hB, hZf, ← sum_add_distrib]; apply sum_congr rfl; intro i _; split_ifs <;> ring
    rw [hsum, Real.exp_sum]
    apply prod_le_prod
    · intro i _; split_ifs
      · apply mul_nonneg (Real.exp_pos _).le; nlinarith [hq0 i, hz0 i]
      · exact zero_le_one
    · intro i _; split_ifs
      · rw [Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (q i * z i)]
      · simp
  set F := univ.filter (fun i => inA i ∧ 0 < αb i) with hF
  have h1 : Zf = ∑ i ∈ F, (1 - γ) * αb i * z i := by
    rw [hF, sum_filter, hZf]; apply sum_congr rfl; intro i _
    by_cases h : inA i
    · by_cases h' : 0 < αb i
      · rw [if_pos h, if_pos ⟨h, h'⟩]; simp only [hq_def]; ring
      · rw [if_pos h, if_neg (fun hh => h' hh.2)]
        have : αb i = 0 := le_antisymm (not_lt.1 h') (hα i).1
        simp only [hq_def, this]; ring
    · rw [if_neg h, if_neg (fun hh => h hh.1)]
  have hZf0 : 0 ≤ Zf := by
    rw [h1]; exact sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by linarith) (hα i).1) (hz0 i))
  have hZf1 : Zf ≤ 1 := by
    rw [h1]
    have hzN : ∀ i, z i * (1 + 4 * N) ≤ 1 := fun i => by nlinarith [hz2 i, hxb i, hx0 i]
    calc ∑ i ∈ F, (1 - γ) * αb i * z i ≤ ∑ i ∈ F, z i := by
          apply sum_le_sum; intro i _
          have := hα i
          have : (1 - γ) * αb i ≤ 1 := by nlinarith
          nlinarith [hz0 i]
      _ ≤ ∑ i ∈ F, 1 / (1 + 4 * N) := by
          apply sum_le_sum; intro i _; rw [le_div_iff₀ (by linarith)]; exact hzN i
      _ = F.card * (1 / (1 + 4 * N)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ N * (1 / (1 + 4 * N)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hc : Zf ^ 2 ≤ N * Y2 := by
    have h2 : (∑ i ∈ F, (1 - γ) * αb i * z i) ^ 2 ≤ F.card * ∑ i ∈ F, ((1 - γ) * αb i * z i) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h3 : ∑ i ∈ F, ((1 - γ) * αb i * z i) ^ 2 ≤ ∑ i ∈ F, αb i * z i ^ 2 := by
      apply sum_le_sum; intro i _
      have := hα i
      have hg2 : (1 - γ) ^ 2 ≤ 1 := by nlinarith
      have ha2 : αb i ^ 2 ≤ αb i := by nlinarith
      have : ((1 - γ) * αb i * z i) ^ 2 = (1 - γ) ^ 2 * αb i ^ 2 * z i ^ 2 := by ring
      rw [this]
      have hy2 := sq_nonneg (z i)
      calc (1 - γ) ^ 2 * αb i ^ 2 * z i ^ 2 ≤ 1 * αb i ^ 2 * z i ^ 2 := by gcongr
        _ ≤ 1 * αb i * z i ^ 2 := by gcongr
        _ = _ := by ring
    have h4 : ∑ i ∈ F, αb i * z i ^ 2 ≤ Y2 := by
      rw [hF, sum_filter, hY2]; apply sum_le_sum; intro i _
      split_ifs with h h'
      · exact le_refl _
      · exact absurd h.1 h'
      · exact mul_nonneg (hα i).1 (sq_nonneg _)
      · exact le_refl _
    have h5 : 0 ≤ ∑ i ∈ F, ((1 - γ) * αb i * z i) ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
    rw [h1]
    calc _ ≤ (F.card : ℝ) * ∑ i ∈ F, ((1 - γ) * αb i * z i) ^ 2 := h2
      _ ≤ N * ∑ i ∈ F, ((1 - γ) * αb i * z i) ^ 2 := mul_le_mul_of_nonneg_right hcard h5
      _ ≤ N * Y2 := mul_le_mul_of_nonneg_left (h3.trans h4) hN
  have hd : Y2 ≤ Yp + D2 := by
    rw [hY2, hYp, hD2, ← sum_add_distrib]; apply sum_le_sum; intro i _
    split_ifs
    · have : αb i ≤ q i := by simp only [hq_def]; nlinarith [hα i]
      nlinarith [sq_nonneg (z i)]
    · simp
  have he : Zf = Zp + D1 := by
    rw [hZf, hZp, hD1, ← sum_add_distrib]; apply sum_congr rfl; intro i _
    split_ifs <;> ring
  have hf : Real.exp B * (1 + Zp + N * Yp) ≤ 1 := by
    have h1 : 1 + Zp + N * Yp ≤ Real.exp (Zp + N * Yp) := by
      linarith [Real.add_one_le_exp (Zp + N * Yp)]
    have h2 : B + (Zp + N * Yp) =
        ∑ i, (if inA i then -lc i + p i * z i + N * p i * z i ^ 2 else 0) := by
      rw [hB, hZp, hYp, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro i _; split_ifs <;> ring
    have h3 : ∑ i, (if inA i then -lc i + p i * z i + N * p i * z i ^ 2 else 0) ≤ 0 := by
      apply sum_nonpos; intro i _; split_ifs
      · exact term_ii_le (hlc i) (hp i) (hε i) hN (hcb i) (hz0 i) (hzq i) (hz2 i)
      · exact le_refl _
    calc Real.exp B * (1 + Zp + N * Yp) ≤ Real.exp B * Real.exp (Zp + N * Yp) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (B + (Zp + N * Yp)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 (h2 ▸ h3)
      _ = 1 := Real.exp_zero
  have hb : Real.exp (B + Zf) ≤ Real.exp B * (1 + Zf + Zf ^ 2) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_quad hZf0 hZf1) (Real.exp_pos _).le
  have hEB := Real.exp_pos B
  calc _ ≤ Real.exp (B + Zf) := ha
    _ ≤ Real.exp B * (1 + Zf + Zf ^ 2) := hb
    _ ≤ Real.exp B * (1 + Zp + N * Yp) + Real.exp B * (D1 + N * D2) := by
        rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hEB.le
        nlinarith
    _ ≤ 1 + Real.exp B * (D1 + N * D2) := by linarith



open Classical in
lemma integrate_bound {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    (att : ι → Set Ω) (hatt : ∀ i, MeasurableSet[m] (att i))
    (q p : ι → Ω → ℝ) (hqm : ∀ i, Measurable[m0] (q i)) (hpm : ∀ i, Measurable[m] (p i))
    (hq : ∀ i ω, |q i ω| ≤ 1) (hp : ∀ i ω, |p i ω| ≤ 1)
    (hmean : ∀ i, μ[(att i).indicator (q i) | m] =ᵐ[μ] (att i).indicator (p i))
    (F W : Ω → ℝ) (hF : Integrable F μ) (hW : Integrable W μ)
    (R : ι → Ω → ℝ) (hRm : ∀ i, Measurable[m] (R i)) (BR : ℝ) (hRb : ∀ i ω, |R i ω| ≤ BR)
    (hle : ∀ ω, F ω ≤ W ω + ∑ i, R i ω *
      ((if ω ∈ att i then q i ω else 0) - (if ω ∈ att i then p i ω else 0))) :
    ∫ ω, F ω ∂μ ≤ ∫ ω, W ω ∂μ := by
  have hind_eq : ∀ (s : Set Ω) (f : Ω → ℝ) ω, (if ω ∈ s then f ω else 0) = s.indicator f ω :=
    fun s f ω => (Set.indicator_apply s f ω).symm
  have hRq : ∀ i, Integrable (fun ω => R i ω * (att i).indicator (q i) ω) μ := fun i =>
    Integrable.of_bound (((hRm i).mono hm le_rfl).mul ((hqm i).indicator (hm _ (hatt i)))).aestronglyMeasurable
      (BR * 1) (Filter.Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        apply mul_le_mul (hRb i ω) _ (abs_nonneg _) ((abs_nonneg _).trans (hRb i ω))
        rw [Set.indicator_apply]; split_ifs
        · exact hq i ω
        · simp))
  have hRp : ∀ i, Integrable (fun ω => R i ω * (att i).indicator (p i) ω) μ := fun i =>
    Integrable.of_bound ((((hRm i).mono hm le_rfl).mul (((hpm i).mono hm le_rfl).indicator
      (hm _ (hatt i))))).aestronglyMeasurable
      (BR * 1) (Filter.Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        apply mul_le_mul (hRb i ω) _ (abs_nonneg _) ((abs_nonneg _).trans (hRb i ω))
        rw [Set.indicator_apply]; split_ifs
        · exact hp i ω
        · simp))
  have hzero : ∀ i, ∫ ω, R i ω * ((if ω ∈ att i then q i ω else 0) -
      (if ω ∈ att i then p i ω else 0)) ∂μ = 0 := by
    intro i
    simp_rw [hind_eq, mul_sub]
    rw [integral_sub (hRq i) (hRp i)]
    have hiq : Integrable ((att i).indicator (q i)) μ :=
      Integrable.of_bound ((hqm i).indicator (hm _ (hatt i))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun ω => by
          rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs
          · exact hq i ω
          · simp))
    rw [integral_mul_condExp_eq hm ((hRm i).stronglyMeasurable) (hRq i) hiq]
    rw [sub_eq_zero]
    apply integral_congr_ae
    filter_upwards [hmean i] with ω hω
    rw [hω]
  have hint2 : Integrable (fun ω => W ω + ∑ i, R i ω *
      ((if ω ∈ att i then q i ω else 0) - (if ω ∈ att i then p i ω else 0))) μ := by
    refine hW.add (integrable_finsetSum _ (fun i _ => ?_))
    simp_rw [hind_eq, mul_sub]
    exact (hRq i).sub (hRp i)
  calc ∫ ω, F ω ∂μ ≤ ∫ ω, (W ω + ∑ i, R i ω *
      ((if ω ∈ att i then q i ω else 0) - (if ω ∈ att i then p i ω else 0))) ∂μ :=
        integral_mono hF hint2 hle
    _ = ∫ ω, W ω ∂μ := by
        rw [integral_add hW (integrable_finsetSum _ (fun i _ => by
          simp_rw [hind_eq, mul_sub]; exact (hRq i).sub (hRp i)))]
        rw [integral_finsetSum _ (fun i _ => by
          simp_rw [hind_eq, mul_sub]; exact (hRq i).sub (hRp i))]
        simp [hzero]


open Classical in
lemma core_step_i {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m g : MeasurableSpace Ω} (hmg : m ≤ g) (hg : g ≤ m0)
    (att : ι → Set Ω) (hatt : ∀ i, MeasurableSet[m] (att i))
    (I αb : ι → Ω → ℝ) (hI01 : ∀ i ω, I i ω = 0 ∨ I i ω = 1) (hIm : ∀ i, Measurable[m0] (I i))
    (hαm : ∀ i, Measurable[g] (αb i)) (hα01 : ∀ i ω, 0 ≤ αb i ω ∧ αb i ω ≤ 1)
    (γ N : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1) (hN : 0 ≤ N)
    (hαpos : ∀ ω, ((univ.filter (fun i => ω ∈ att i ∧ 0 < αb i ω)).card : ℝ) ≤ N)
    (hind : ∀ (J : Finset ι) (b : ι → Bool),
      μ[(⋂ i ∈ J, att i).indicator (fun ω => ∏ i ∈ J, if b i = true then I i ω else 1 - I i ω) | g]
        =ᵐ[μ] (⋂ i ∈ J, att i).indicator (fun ω => ∏ i ∈ J,
          if b i = true then γ + (1 - γ) * αb i ω else 1 - (γ + (1 - γ) * αb i ω)))
    (p ε c : ι → Ω → ℝ) (hpm : ∀ i, Measurable[m] (p i)) (hεm : ∀ i, Measurable[m] (ε i))
    (hcm : ∀ i, Measurable[m] (c i))
    (hp : ∀ i ω, 0 < p i ω ∧ p i ω ≤ 1) (hε : ∀ i ω, 0 ≤ ε i ω ∧ ε i ω ≤ 1 / 2)
    (hc0 : ∀ i ω, 0 ≤ c i ω) (lam : ℝ) (hlam : 0 < lam)
    (hcb : ∀ i ω, (1 + N) * lam * c i ω ≤ ε i ω * p i ω)
    (hmean : ∀ i, μ[(att i).indicator (fun ω => γ + (1 - γ) * αb i ω) | m] =ᵐ[μ]
      (att i).indicator (p i))
    (W : Ω → ℝ) (hWm : Measurable[m] W) (hW0 : ∀ ω, 0 ≤ W ω) (BW : ℝ) (hWb : ∀ ω, W ω ≤ BW) :
    ∫ ω, W ω * Real.exp (lam * ∑ i, (if ω ∈ att i then
        c i ω * (1 - I i ω / ((1 - ε i ω) * p i ω)) else 0)) ∂μ ≤ ∫ ω, W ω ∂μ := by
  have hm0 : m ≤ m0 := hmg.trans hg
  set q : ι → Ω → ℝ := fun i ω => γ + (1 - γ) * αb i ω with hq_def
  set x : ι → Ω → ℝ := fun i ω => lam * c i ω / ((1 - ε i ω) * p i ω) with hx_def
  set u : ι → Ω → ℝ := fun i ω => Real.exp (lam * c i ω) with hu_def
  set v : ι → Ω → ℝ := fun i ω => Real.exp (lam * c i ω - x i ω) with hv_def
  have hlc : ∀ i ω, lam * c i ω ≤ 1 / 2 := fun i ω => by
    have h1 := hcb i ω; have h2 := hε i ω; have h3 := hp i ω
    have h4 : 0 ≤ N * (lam * c i ω) := mul_nonneg hN (mul_nonneg hlam.le (hc0 i ω))
    nlinarith
  have hx0 : ∀ i ω, 0 ≤ x i ω := fun i ω => by
    have := hε i ω; have := hp i ω; simp only [hx_def]
    apply div_nonneg (mul_nonneg hlam.le (hc0 i ω)); nlinarith
  have hqm : ∀ i, Measurable[m0] (q i) := fun i =>
    (measurable_const.add (measurable_const.mul ((hαm i).mono hg le_rfl)))
  have hq01 : ∀ i ω, 0 ≤ q i ω ∧ q i ω ≤ 1 := fun i ω => by
    have := hα01 i ω; simp only [hq_def]; constructor <;> nlinarith
  have hxm : ∀ i, Measurable[m] (x i) := fun i =>
    (measurable_const.mul (hcm i)).div ((measurable_const.sub (hεm i)).mul (hpm i))
  have hum : ∀ i, Measurable[m] (u i) := fun i => (measurable_const.mul (hcm i)).exp
  have hvm : ∀ i, Measurable[m] (v i) := fun i => ((measurable_const.mul (hcm i)).sub (hxm i)).exp
  have he3 : Real.exp (1 / 2) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    linarith
  have hub : ∀ i ω, |u i ω| ≤ 3 := fun i ω => by
    simp only [hu_def]; rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.2 (hlc i ω)).trans he3
  have hvb : ∀ i ω, |v i ω| ≤ 3 := fun i ω => by
    simp only [hv_def]; rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.2 (by linarith [hlc i ω, hx0 i ω])).trans he3
  -- step 1
  have hstep1 : ∀ ω, W ω * Real.exp (lam * ∑ i, (if ω ∈ att i then
        c i ω * (1 - I i ω / ((1 - ε i ω) * p i ω)) else 0)) =
      W ω * ∏ i, (if ω ∈ att i then u i ω * (1 - I i ω) + v i ω * I i ω else 1) := by
    intro ω; congr 1
    rw [mul_sum, Real.exp_sum]
    apply prod_congr rfl; intro i _
    by_cases h : ω ∈ att i
    · simp only [if_pos h, hu_def, hv_def, hx_def]
      rcases hI01 i ω with h' | h'
      · rw [h']; simp
      · rw [h']; simp only [sub_self, mul_zero, zero_add, mul_one]; congr 1; ring
    · simp [if_neg h]
  -- step 2
  have hB1 : (1:ℝ) ≤ max BW 3 := le_max_of_le_right (by norm_num)
  have hstep2 := expand_integral hmg hg att hatt I q hIm hqm
    (fun i ω => by rcases hI01 i ω with h | h <;> rw [h] <;> norm_num) hq01 hind u v hum hvm W hWm
    (max BW 3) hB1 (fun ω => ⟨by rw [abs_of_nonneg (hW0 ω)]; exact le_max_of_le_left (hWb ω),
      fun i => ⟨(hub i ω).trans (le_max_right _ _), (hvb i ω).trans (le_max_right _ _)⟩⟩)
  rw [integral_congr_ae (Filter.Eventually.of_forall hstep1), hstep2]
  -- step 3
  set y : ι → Ω → ℝ := fun i ω => 1 - Real.exp (-(x i ω)) with hy_def
  set Φ : Ω → ℝ := fun ω => Real.exp (∑ i, if ω ∈ att i then lam * c i ω - γ * y i ω else 0)
    with hΦ_def
  have hym : ∀ i, Measurable[m] (y i) := fun i => measurable_const.sub (hxm i).neg.exp
  have hy01 : ∀ i ω, 0 ≤ y i ω ∧ y i ω ≤ 1 := fun i ω => by
    simp only [hy_def]
    constructor
    · have := Real.exp_le_one_iff.2 (neg_nonpos.2 (hx0 i ω)); linarith
    · linarith [Real.exp_pos (-(x i ω))]
  have hΦm : Measurable[m] Φ := by
    apply Measurable.exp
    apply Finset.measurable_sum; intro i _
    exact Measurable.ite (hatt i) ((measurable_const.mul (hcm i)).sub (measurable_const.mul (hym i)))
      measurable_const
  have hΦb : ∀ ω, 0 < Φ ω ∧ Φ ω ≤ Real.exp (Fintype.card ι) := fun ω => by
    refine ⟨Real.exp_pos _, Real.exp_le_exp.2 ?_⟩
    calc (∑ i, if ω ∈ att i then lam * c i ω - γ * y i ω else 0) ≤ ∑ _i : ι, (1:ℝ) := by
          apply sum_le_sum; intro i _; split_ifs
          · have := hlc i ω; have := hy01 i ω; nlinarith [hγ.1]
          · norm_num
      _ = Fintype.card ι := by simp
  set R : ι → Ω → ℝ := fun i ω => -(W ω * Φ ω * (y i ω - N / 2 * y i ω ^ 2)) with hR_def
  have hFm : Measurable[m0] (fun ω => W ω * ∏ i, (if ω ∈ att i then u i ω * (1 - q i ω) +
      v i ω * q i ω else 1)) := by
    refine (hWm.mono hm0 le_rfl).mul (Finset.measurable_prod _ (fun i _ => ?_))
    exact Measurable.ite (hm0 _ (hatt i)) ((((hum i).mono hm0 le_rfl).mul (measurable_const.sub (hqm i))).add
      (((hvm i).mono hm0 le_rfl).mul (hqm i))) measurable_const
  have hFint : Integrable (fun ω => W ω * ∏ i, (if ω ∈ att i then u i ω * (1 - q i ω) +
      v i ω * q i ω else 1)) μ := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (BW * 6 ^ Fintype.card ι)
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 ω)]
    apply mul_le_mul (hWb ω) _ (abs_nonneg _) ((hW0 ω).trans (hWb ω))
    apply abs_prod_le _ _ 6 (by norm_num)
    intro i _; split_ifs
    · have := hq01 i ω
      calc |u i ω * (1 - q i ω) + v i ω * q i ω| ≤ |u i ω * (1 - q i ω)| + |v i ω * q i ω| :=
            abs_add_le _ _
        _ = |u i ω| * (1 - q i ω) + |v i ω| * q i ω := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - q i ω), abs_of_nonneg this.1]
        _ ≤ 3 * 1 + 3 * 1 := by gcongr <;> first | exact hub i ω | exact hvb i ω | linarith
        _ = 6 := by norm_num
    · norm_num
  have hWint : Integrable W μ :=
    Integrable.of_bound (hWm.mono hm0 le_rfl).aestronglyMeasurable BW
      (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hW0 ω)]; exact hWb ω))
  refine integrate_bound hm0 att hatt q p hqm hpm
    (fun i ω => by rw [abs_le]; constructor <;> linarith [hq01 i ω])
    (fun i ω => by rw [abs_le]; constructor <;> linarith [hp i ω]) hmean _ W hFint hWint R
    (fun i => ((hWm.mul hΦm).mul ((hym i).sub (measurable_const.mul ((hym i).pow_const 2)))).neg)
    (BW * Real.exp (Fintype.card ι) * (1 + N / 2)) (fun i ω => ?_) (fun ω => ?_)
  · simp only [hR_def]
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hW0 ω), abs_of_pos (hΦb ω).1]
    have hy := hy01 i ω
    have hy2 : y i ω ^ 2 ≤ 1 := by nlinarith
    have hNy : 0 ≤ N / 2 * y i ω ^ 2 := by positivity
    have hNy2 : N / 2 * y i ω ^ 2 ≤ N / 2 := by nlinarith
    have hab : |y i ω - N / 2 * y i ω ^ 2| ≤ 1 + N / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hW1 := hWb ω
    have hΦ1 := (hΦb ω).2
    have hΦ0 := (hΦb ω).1
    have hBW0 : 0 ≤ BW := (hW0 ω).trans hW1
    refine mul_le_mul (mul_le_mul hW1 hΦ1 hΦ0.le hBW0) hab (abs_nonneg _) ?_
    exact mul_nonneg hBW0 (Real.exp_pos _).le
  · -- pointwise
    have hpw := pointwise_i (fun i => ω ∈ att i) (fun i => lam * c i ω) (fun i => p i ω)
      (fun i => ε i ω) (fun i => αb i ω) γ N hγ hN (fun i => mul_nonneg hlam.le (hc0 i ω))
      (fun i => hp i ω) (fun i => hε i ω) (fun i => by rw [← mul_assoc]; exact hcb i ω)
      (fun i => hα01 i ω) (hαpos ω)
    have hfac : ∏ i, (if ω ∈ att i then u i ω * (1 - q i ω) + v i ω * q i ω else 1) =
        ∏ i, (if ω ∈ att i then Real.exp (lam * c i ω) *
          (1 - (γ + (1 - γ) * αb i ω) * (1 - Real.exp (-(lam * c i ω / ((1 - ε i ω) * p i ω)))))
          else 1) := by
      apply prod_congr rfl; intro i _
      split_ifs
      · simp only [hu_def, hv_def, hq_def, hx_def]
        rw [show lam * c i ω - lam * c i ω / ((1 - ε i ω) * p i ω) =
          lam * c i ω + -(lam * c i ω / ((1 - ε i ω) * p i ω)) by ring, Real.exp_add]
        ring
      · rfl
    rw [hfac]
    have hsumR : ∑ i, R i ω * ((if ω ∈ att i then q i ω else 0) - (if ω ∈ att i then p i ω else 0))
        = -(W ω * (Φ ω * ∑ i, (y i ω - N / 2 * y i ω ^ 2) *
          ((if ω ∈ att i then q i ω else 0) - (if ω ∈ att i then p i ω else 0)))) := by
      simp only [hR_def, mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl; intros; ring
    rw [hsumR]
    have := mul_le_mul_of_nonneg_left hpw (hW0 ω)
    simp only [hΦ_def, hy_def, hq_def, hx_def] at this ⊢
    linarith

open Classical in
lemma core_step_ii {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m g : MeasurableSpace Ω} (hmg : m ≤ g) (hg : g ≤ m0)
    (att : ι → Set Ω) (hatt : ∀ i, MeasurableSet[m] (att i))
    (I αb : ι → Ω → ℝ) (hI01 : ∀ i ω, I i ω = 0 ∨ I i ω = 1) (hIm : ∀ i, Measurable[m0] (I i))
    (hαm : ∀ i, Measurable[g] (αb i)) (hα01 : ∀ i ω, 0 ≤ αb i ω ∧ αb i ω ≤ 1)
    (γ N : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1) (hN : 0 ≤ N)
    (hαpos : ∀ ω, ((univ.filter (fun i => ω ∈ att i ∧ 0 < αb i ω)).card : ℝ) ≤ N)
    (hind : ∀ (J : Finset ι) (b : ι → Bool),
      μ[(⋂ i ∈ J, att i).indicator (fun ω => ∏ i ∈ J, if b i = true then I i ω else 1 - I i ω) | g]
        =ᵐ[μ] (⋂ i ∈ J, att i).indicator (fun ω => ∏ i ∈ J,
          if b i = true then γ + (1 - γ) * αb i ω else 1 - (γ + (1 - γ) * αb i ω)))
    (p ε c : ι → Ω → ℝ) (hpm : ∀ i, Measurable[m] (p i)) (hεm : ∀ i, Measurable[m] (ε i))
    (hcm : ∀ i, Measurable[m] (c i))
    (hp : ∀ i ω, 0 < p i ω ∧ p i ω ≤ 1) (hε : ∀ i ω, 0 ≤ ε i ω ∧ ε i ω ≤ 1 / 2)
    (hc0 : ∀ i ω, 0 ≤ c i ω) (lam : ℝ) (hlam : 0 < lam)
    (hcb : ∀ i ω, (1 + 4 * N) * lam * c i ω ≤ ε i ω * p i ω)
    (hmean : ∀ i, μ[(att i).indicator (fun ω => γ + (1 - γ) * αb i ω) | m] =ᵐ[μ]
      (att i).indicator (p i))
    (W : Ω → ℝ) (hWm : Measurable[m] W) (hW0 : ∀ ω, 0 ≤ W ω) (BW : ℝ) (hWb : ∀ ω, W ω ≤ BW) :
    ∫ ω, W ω * Real.exp (lam * ∑ i, (if ω ∈ att i then
        c i ω * (I i ω / ((1 + ε i ω) * p i ω) - 1) else 0)) ∂μ ≤ ∫ ω, W ω ∂μ := by
  have hm0 : m ≤ m0 := hmg.trans hg
  set q : ι → Ω → ℝ := fun i ω => γ + (1 - γ) * αb i ω with hq_def
  set x : ι → Ω → ℝ := fun i ω => lam * c i ω / ((1 + ε i ω) * p i ω) with hx_def
  set u : ι → Ω → ℝ := fun i ω => Real.exp (-(lam * c i ω)) with hu_def
  set v : ι → Ω → ℝ := fun i ω => Real.exp (-(lam * c i ω) + x i ω) with hv_def
  have hlc0 : ∀ i ω, 0 ≤ lam * c i ω := fun i ω => mul_nonneg hlam.le (hc0 i ω)
  have hxh : ∀ i ω, x i ω ≤ 1 / 2 := fun i ω => by
    have h1 := hcb i ω; have h2 := hε i ω; have h3 := hp i ω
    have h4 : 0 ≤ N * (lam * c i ω) := mul_nonneg hN (hlc0 i ω)
    simp only [hx_def]
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have hx0 : ∀ i ω, 0 ≤ x i ω := fun i ω => by
    have := hε i ω; have := hp i ω; simp only [hx_def]
    apply div_nonneg (mul_nonneg hlam.le (hc0 i ω)); nlinarith
  have hqm : ∀ i, Measurable[m0] (q i) := fun i =>
    (measurable_const.add (measurable_const.mul ((hαm i).mono hg le_rfl)))
  have hq01 : ∀ i ω, 0 ≤ q i ω ∧ q i ω ≤ 1 := fun i ω => by
    have := hα01 i ω; simp only [hq_def]; constructor <;> nlinarith
  have hxm : ∀ i, Measurable[m] (x i) := fun i =>
    (measurable_const.mul (hcm i)).div ((measurable_const.add (hεm i)).mul (hpm i))
  have hum : ∀ i, Measurable[m] (u i) := fun i => (measurable_const.mul (hcm i)).neg.exp
  have hvm : ∀ i, Measurable[m] (v i) := fun i => ((measurable_const.mul (hcm i)).neg.add (hxm i)).exp
  have he3 : Real.exp (1 / 2) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    linarith
  have hub : ∀ i ω, |u i ω| ≤ 3 := fun i ω => by
    simp only [hu_def]; rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.2 (by linarith [hlc0 i ω])).trans he3
  have hvb : ∀ i ω, |v i ω| ≤ 3 := fun i ω => by
    simp only [hv_def]; rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.2 (by linarith [hlc0 i ω, hxh i ω])).trans he3
  -- step 1
  have hstep1 : ∀ ω, W ω * Real.exp (lam * ∑ i, (if ω ∈ att i then
        c i ω * (I i ω / ((1 + ε i ω) * p i ω) - 1) else 0)) =
      W ω * ∏ i, (if ω ∈ att i then u i ω * (1 - I i ω) + v i ω * I i ω else 1) := by
    intro ω; congr 1
    rw [mul_sum, Real.exp_sum]
    apply prod_congr rfl; intro i _
    by_cases h : ω ∈ att i
    · simp only [if_pos h, hu_def, hv_def, hx_def]
      rcases hI01 i ω with h' | h'
      · rw [h']; simp only [zero_div, zero_sub, sub_zero, mul_one, mul_zero, add_zero]; congr 1; ring
      · rw [h']; simp only [sub_self, mul_zero, zero_add, mul_one]; congr 1; ring
    · simp [if_neg h]
  -- step 2
  have hB1 : (1:ℝ) ≤ max BW 3 := le_max_of_le_right (by norm_num)
  have hstep2 := expand_integral hmg hg att hatt I q hIm hqm
    (fun i ω => by rcases hI01 i ω with h | h <;> rw [h] <;> norm_num) hq01 hind u v hum hvm W hWm
    (max BW 3) hB1 (fun ω => ⟨by rw [abs_of_nonneg (hW0 ω)]; exact le_max_of_le_left (hWb ω),
      fun i => ⟨(hub i ω).trans (le_max_right _ _), (hvb i ω).trans (le_max_right _ _)⟩⟩)
  rw [integral_congr_ae (Filter.Eventually.of_forall hstep1), hstep2]
  -- step 3
  set y : ι → Ω → ℝ := fun i ω => Real.exp (x i ω) - 1 with hy_def
  set Φ : Ω → ℝ := fun ω => Real.exp (∑ i, if ω ∈ att i then -(lam * c i ω) + γ * y i ω else 0)
    with hΦ_def
  have hym : ∀ i, Measurable[m] (y i) := fun i => (hxm i).exp.sub measurable_const
  have hy01 : ∀ i ω, 0 ≤ y i ω ∧ y i ω ≤ 1 := fun i ω => by
    simp only [hy_def]
    constructor
    · linarith [Real.one_le_exp (hx0 i ω)]
    · have : Real.exp (x i ω) ≤ 2 := by
        have := exp_le_quad (hx0 i ω) (by linarith [hxh i ω])
        nlinarith [hxh i ω, hx0 i ω]
      linarith
  have hΦm : Measurable[m] Φ := by
    apply Measurable.exp
    apply Finset.measurable_sum; intro i _
    exact Measurable.ite (hatt i) ((measurable_const.mul (hcm i)).neg.add (measurable_const.mul (hym i)))
      measurable_const
  have hΦb : ∀ ω, 0 < Φ ω ∧ Φ ω ≤ Real.exp (Fintype.card ι) := fun ω => by
    refine ⟨Real.exp_pos _, Real.exp_le_exp.2 ?_⟩
    calc (∑ i, if ω ∈ att i then -(lam * c i ω) + γ * y i ω else 0) ≤ ∑ _i : ι, (1:ℝ) := by
          apply sum_le_sum; intro i _; split_ifs
          · have := hlc0 i ω; have := hy01 i ω; nlinarith [hγ.1, hγ.2]
          · norm_num
      _ = Fintype.card ι := by simp
  set R : ι → Ω → ℝ := fun i ω => W ω * Φ ω * (y i ω + N * y i ω ^ 2) with hR_def
  have hFm : Measurable[m0] (fun ω => W ω * ∏ i, (if ω ∈ att i then u i ω * (1 - q i ω) +
      v i ω * q i ω else 1)) := by
    refine (hWm.mono hm0 le_rfl).mul (Finset.measurable_prod _ (fun i _ => ?_))
    exact Measurable.ite (hm0 _ (hatt i)) ((((hum i).mono hm0 le_rfl).mul (measurable_const.sub (hqm i))).add
      (((hvm i).mono hm0 le_rfl).mul (hqm i))) measurable_const
  have hFint : Integrable (fun ω => W ω * ∏ i, (if ω ∈ att i then u i ω * (1 - q i ω) +
      v i ω * q i ω else 1)) μ := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (BW * 6 ^ Fintype.card ι)
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 ω)]
    apply mul_le_mul (hWb ω) _ (abs_nonneg _) ((hW0 ω).trans (hWb ω))
    apply abs_prod_le _ _ 6 (by norm_num)
    intro i _; split_ifs
    · have := hq01 i ω
      calc |u i ω * (1 - q i ω) + v i ω * q i ω| ≤ |u i ω * (1 - q i ω)| + |v i ω * q i ω| :=
            abs_add_le _ _
        _ = |u i ω| * (1 - q i ω) + |v i ω| * q i ω := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - q i ω), abs_of_nonneg this.1]
        _ ≤ 3 * 1 + 3 * 1 := by gcongr <;> first | exact hub i ω | exact hvb i ω | linarith
        _ = 6 := by norm_num
    · norm_num
  have hWint : Integrable W μ :=
    Integrable.of_bound (hWm.mono hm0 le_rfl).aestronglyMeasurable BW
      (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hW0 ω)]; exact hWb ω))
  refine integrate_bound hm0 att hatt q p hqm hpm
    (fun i ω => by rw [abs_le]; constructor <;> linarith [hq01 i ω])
    (fun i ω => by rw [abs_le]; constructor <;> linarith [hp i ω]) hmean _ W hFint hWint R
    (fun i => ((hWm.mul hΦm).mul ((hym i).add (measurable_const.mul ((hym i).pow_const 2)))))
    (BW * Real.exp (Fintype.card ι) * (1 + N)) (fun i ω => ?_) (fun ω => ?_)
  · simp only [hR_def]
    rw [abs_mul, abs_mul, abs_of_nonneg (hW0 ω), abs_of_pos (hΦb ω).1]
    have hy := hy01 i ω
    have hy2 : y i ω ^ 2 ≤ 1 := by nlinarith
    have hNy : 0 ≤ N * y i ω ^ 2 := by positivity
    have hNy2 : N * y i ω ^ 2 ≤ N := by nlinarith
    have hab : |y i ω + N * y i ω ^ 2| ≤ 1 + N := by
      rw [abs_le]; constructor <;> linarith
    have hW1 := hWb ω
    have hΦ1 := (hΦb ω).2
    have hΦ0 := (hΦb ω).1
    have hBW0 : 0 ≤ BW := (hW0 ω).trans hW1
    refine mul_le_mul (mul_le_mul hW1 hΦ1 hΦ0.le hBW0) hab (abs_nonneg _) ?_
    exact mul_nonneg hBW0 (Real.exp_pos _).le
  · -- pointwise
    have hpw := pointwise_ii (fun i => ω ∈ att i) (fun i => lam * c i ω) (fun i => p i ω)
      (fun i => ε i ω) (fun i => αb i ω) γ N hγ hN (fun i => mul_nonneg hlam.le (hc0 i ω))
      (fun i => (hp i ω).1) (fun i => hε i ω) (fun i => by rw [← mul_assoc]; exact hcb i ω)
      (fun i => hα01 i ω) (hαpos ω)
    have hfac : ∏ i, (if ω ∈ att i then u i ω * (1 - q i ω) + v i ω * q i ω else 1) =
        ∏ i, (if ω ∈ att i then Real.exp (-(lam * c i ω)) *
          (1 + (γ + (1 - γ) * αb i ω) * (Real.exp (lam * c i ω / ((1 + ε i ω) * p i ω)) - 1))
          else 1) := by
      apply prod_congr rfl; intro i _
      split_ifs
      · simp only [hu_def, hv_def, hq_def, hx_def]
        rw [Real.exp_add]
        ring
      · rfl
    rw [hfac]
    have hsumR : ∑ i, R i ω * ((if ω ∈ att i then q i ω else 0) - (if ω ∈ att i then p i ω else 0))
        = W ω * (Φ ω * ∑ i, (y i ω + N * y i ω ^ 2) *
          ((if ω ∈ att i then q i ω else 0) - (if ω ∈ att i then p i ω else 0))) := by
      simp only [hR_def, mul_sum]
      apply sum_congr rfl; intros; ring
    rw [hsumR]
    have := mul_le_mul_of_nonneg_left hpw (hW0 ω)
    simp only [hΦ_def, hy_def, hq_def, hx_def] at this ⊢
    linarith

lemma final_markov {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (Dt : ℕ → Ω → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hDm : ∀ κ, Measurable[ℱ (κ + 1)] (Dt κ)) (Bd : ℝ) (hDb : ∀ κ ω, lam * Dt κ ω ≤ Bd)
    (hstep : ∀ κ (W : Ω → ℝ), Measurable[ℱ κ] W → (∀ ω, 0 ≤ W ω) → ∀ BW : ℝ, (∀ ω, W ω ≤ BW) →
      ∫ ω, W ω * Real.exp (lam * Dt κ ω) ∂μ ≤ ∫ ω, W ω ∂μ)
    (K : ℕ) (δ' : ℝ) (hδ : 0 < δ') :
    μ {ω | Real.log (1 / δ') / lam < ∑ κ ∈ Finset.range K, Dt κ ω} ≤ ENNReal.ofReal δ' := by
  set Wn : ℕ → Ω → ℝ := fun n ω => Real.exp (lam * ∑ κ ∈ Finset.range n, Dt κ ω) with hWn
  have hWm : ∀ n, Measurable[ℱ n] (Wn n) := by
    intro n
    apply Measurable.exp
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro κ hκ
    exact (hDm κ).mono (ℱ.mono (Finset.mem_range.1 hκ)) le_rfl
  have hWb : ∀ n ω, Wn n ω ≤ Real.exp (n * Bd) := by
    intro n ω
    apply Real.exp_le_exp.2
    rw [Finset.mul_sum]
    calc ∑ κ ∈ Finset.range n, lam * Dt κ ω ≤ ∑ _κ ∈ Finset.range n, Bd :=
          Finset.sum_le_sum (fun κ _ => hDb κ ω)
      _ = n * Bd := by simp
  have hW0 : ∀ n ω, 0 ≤ Wn n ω := fun n ω => (Real.exp_pos _).le
  have hint : ∀ n, Integrable (Wn n) μ := fun n =>
    Integrable.of_bound ((hWm n).mono (ℱ.le n) le_rfl).aestronglyMeasurable (Real.exp (n * Bd))
      (Filter.Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 n ω)]; exact hWb n ω))
  have hclaim : ∀ n, ∫ ω, Wn n ω ∂μ ≤ 1 := by
    intro n
    induction n with
    | zero => simp [hWn]
    | succ n ih =>
      have : ∀ ω, Wn (n + 1) ω = Wn n ω * Real.exp (lam * Dt n ω) := by
        intro ω; simp only [hWn]; rw [Finset.sum_range_succ, mul_add, Real.exp_add]
      simp_rw [this]
      exact (hstep n (Wn n) (hWm n) (hW0 n) _ (hWb n)).trans ih
  have hsub : {ω | Real.log (1 / δ') / lam < ∑ κ ∈ Finset.range K, Dt κ ω} ⊆
      {ω | 1 / δ' ≤ Wn K ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : Real.log (1 / δ') < lam * ∑ κ ∈ Finset.range K, Dt κ ω := by
      rw [div_lt_iff₀ hlam] at hω; linarith
    have h2 := Real.exp_lt_exp.2 h1
    rw [Real.exp_log (by positivity)] at h2
    exact h2.le
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall (hW0 K))
    (hint K) (1 / δ')
  have hreal : μ.real {ω | 1 / δ' ≤ Wn K ω} ≤ δ' := by
    have h3 := hmk.trans (hclaim K)
    have h4 : (1 / δ') * μ.real {ω | 1 / δ' ≤ Wn K ω} ≤ 1 := h3
    rw [one_div, inv_mul_le_iff₀ hδ, mul_one] at h4
    simpa [one_div] using h4
  calc μ {ω | Real.log (1 / δ') / lam < ∑ κ ∈ Finset.range K, Dt κ ω}
      ≤ μ {ω | 1 / δ' ≤ Wn K ω} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | 1 / δ' ≤ Wn K ω}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ ≤ ENNReal.ofReal δ' := ENNReal.ofReal_le_ofReal hreal


lemma pr_le_one_ae {Ω ι : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Countable ι]
    (ℱ : Filtration ℕ m0) (𝒯 : ℕ → MeasurableSpace Ω) (h𝒯 : ∀ κ, 𝒯 κ ≤ ℱ (κ + 1))
    (γ : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1) (att : ι → ℕ → Set Ω) (hatt : ∀ i κ, MeasurableSet[ℱ κ] (att i κ))
    (αb : ι → ℕ → Ω → ℝ) (hαm : ∀ i κ, Measurable[ℱ κ ⊔ 𝒯 κ] (αb i κ))
    (hα01 : ∀ i κ ω, 0 ≤ αb i κ ω ∧ αb i κ ω ≤ 1) (pr : ι → Ω → ℝ)
    (hmean : ∀ i κ, μ[(att i κ).indicator (fun ω => γ + (1 - γ) * αb i κ ω) | ℱ κ] =ᵐ[μ]
      (att i κ).indicator (pr i)) :
    ∀ᵐ ω ∂μ, ∀ i κ, ω ∈ att i κ → pr i ω ≤ 1 := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro κ
  have hgm : ℱ κ ⊔ 𝒯 κ ≤ m0 := sup_le (ℱ.le κ) ((h𝒯 κ).trans (ℱ.le (κ + 1)))
  have hqm : Measurable[m0] (fun ω => γ + (1 - γ) * αb i κ ω) :=
    measurable_const.add (measurable_const.mul ((hαm i κ).mono hgm le_rfl))
  have hfm : Measurable[m0] ((att i κ).indicator (fun ω => γ + (1 - γ) * αb i κ ω)) :=
    hqm.indicator (ℱ.le κ _ (hatt i κ))
  have hq1 : ∀ ω, (att i κ).indicator (fun ω => γ + (1 - γ) * αb i κ ω) ω ≤ 1 := by
    intro ω; by_cases h : ω ∈ att i κ
    · rw [Set.indicator_of_mem h]; have := hα01 i κ ω; nlinarith
    · rw [Set.indicator_of_notMem h]; norm_num
  have hq0 : ∀ ω, 0 ≤ (att i κ).indicator (fun ω => γ + (1 - γ) * αb i κ ω) ω := by
    intro ω; by_cases h : ω ∈ att i κ
    · rw [Set.indicator_of_mem h]; have := hα01 i κ ω; nlinarith
    · rw [Set.indicator_of_notMem h]
  have hfi : Integrable ((att i κ).indicator (fun ω => γ + (1 - γ) * αb i κ ω)) μ :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hq0 ω)]; exact hq1 ω)
  have hmono := condExp_mono (m := ℱ κ) hfi (integrable_const (1:ℝ))
    (Filter.Eventually.of_forall hq1)
  rw [condExp_const (ℱ.le κ)] at hmono
  filter_upwards [hmono, hmean i κ] with ω h1 h2 hω
  rw [h2, Set.indicator_of_mem hω] at h1
  exact h1

open Classical in
lemma part_i {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (𝒯 : ℕ → MeasurableSpace Ω) (h𝒯 : ∀ κ, 𝒯 κ ≤ ℱ (κ + 1))
    {ι : Type*} [Fintype ι] (K : ℕ) (γ ν H : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (att : ι → ℕ → Set Ω) (hatt : ∀ i κ, MeasurableSet[ℱ κ] (att i κ))
    (I : ι → ℕ → Ω → ℝ) (hI01 : ∀ i κ ω, I i κ ω = 0 ∨ I i κ ω = 1)
    (hIm : ∀ i κ, Measurable[ℱ (κ + 1)] (I i κ))
    (αb : ι → ℕ → Ω → ℝ) (hαm : ∀ i κ, Measurable[ℱ κ ⊔ 𝒯 κ] (αb i κ))
    (hα01 : ∀ i κ ω, 0 ≤ αb i κ ω ∧ αb i κ ω ≤ 1)
    (hαpos : ∀ κ ω,
      ((Finset.univ.filter (fun i => ω ∈ att i κ ∧ 0 < αb i κ ω)).card : ℝ) ≤ ν * H)
    (hind : ∀ κ (J : Finset ι) (b : ι → Bool),
      μ[(⋂ i ∈ J, att i κ).indicator
          (fun ω => ∏ i ∈ J, if b i = true then I i κ ω else 1 - I i κ ω) | ℱ κ ⊔ 𝒯 κ] =ᵐ[μ]
        (⋂ i ∈ J, att i κ).indicator (fun ω => ∏ i ∈ J,
          if b i = true then γ + (1 - γ) * αb i κ ω else 1 - (γ + (1 - γ) * αb i κ ω)))
    (pr : ι → Ω → ℝ) (hp : ∀ i ω, 0 < pr i ω)
    (hmean : ∀ i κ, μ[(att i κ).indicator (fun ω => γ + (1 - γ) * αb i κ ω) | ℱ κ] =ᵐ[μ]
      (att i κ).indicator (pr i))
    (ε : ι → Ω → ℝ) (hε : ∀ i ω, 0 ≤ ε i ω ∧ ε i ω ≤ 1 / 2)
    (hpε : ∀ i κ, Measurable[ℱ κ] ((att i κ).indicator (pr i)) ∧
      Measurable[ℱ κ] ((att i κ).indicator (ε i)))
    (c : ι → ℕ → Ω → ℝ) (hc0 : ∀ i κ ω, 0 ≤ c i κ ω) (hcm : ∀ i κ, Measurable[ℱ κ] (c i κ))
    (lam δ' : ℝ) (hlam : 0 < lam) (hδ : 0 < δ')
    (hcond : ∀ i κ ω, ω ∈ att i κ → (1 + ν * H) * lam * c i κ ω ≤ ε i ω * pr i ω) :
    μ {ω | Real.log (1 / δ') / lam < ∑ κ ∈ Finset.range K, ∑ i, (att i κ).indicator
          (fun ω => c i κ ω * (1 - I i κ ω / ((1 - ε i ω) * pr i ω))) ω} ≤ ENNReal.ofReal δ' := by
  have hN : 0 ≤ ν * H := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact le_trans (Nat.cast_nonneg _) (hαpos 0 ω)
  have hgood := pr_le_one_ae μ ℱ 𝒯 h𝒯 γ hγ att hatt αb hαm hα01 pr hmean
  set N := ν * H with hNdef
  have hMpos : 0 < (1 + N) * lam := by positivity
  set pt : ι → ℕ → Ω → ℝ := fun i κ ω =>
    if ω ∈ att i κ then min ((att i κ).indicator (pr i) ω) 1 else 1 with hpt
  set et : ι → ℕ → Ω → ℝ := fun i κ ω => (att i κ).indicator (ε i) ω with het
  set ct : ι → ℕ → Ω → ℝ := fun i κ ω =>
    if ω ∈ att i κ then min (c i κ ω) (et i κ ω * pt i κ ω / ((1 + N) * lam)) else 0 with hct
  have hptm : ∀ i κ, Measurable[ℱ κ] (pt i κ) := fun i κ =>
    Measurable.ite (hatt i κ) (((hpε i κ).1).min measurable_const) measurable_const
  have hetm : ∀ i κ, Measurable[ℱ κ] (et i κ) := fun i κ => (hpε i κ).2
  have hctm : ∀ i κ, Measurable[ℱ κ] (ct i κ) := fun i κ =>
    Measurable.ite (hatt i κ) ((hcm i κ).min (((hetm i κ).mul (hptm i κ)).div_const _))
      measurable_const
  have hptb : ∀ i κ ω, 0 < pt i κ ω ∧ pt i κ ω ≤ 1 := by
    intro i κ ω
    by_cases h : ω ∈ att i κ
    · simp only [hpt, if_pos h, Set.indicator_of_mem h]
      exact ⟨lt_min (hp i ω) one_pos, min_le_right _ _⟩
    · simp only [hpt, if_neg h]; norm_num
  have hetb : ∀ i κ ω, 0 ≤ et i κ ω ∧ et i κ ω ≤ 1 / 2 := by
    intro i κ ω
    by_cases h : ω ∈ att i κ
    · simp only [het, Set.indicator_of_mem h]; exact hε i ω
    · simp only [het, Set.indicator_of_notMem h]; norm_num
  have hct0 : ∀ i κ ω, 0 ≤ ct i κ ω := by
    intro i κ ω
    by_cases h : ω ∈ att i κ
    · simp only [hct, if_pos h]
      exact le_min (hc0 i κ ω)
        (div_nonneg (mul_nonneg (hetb i κ ω).1 (hptb i κ ω).1.le) hMpos.le)
    · simp only [hct, if_neg h]; exact le_rfl
  have hctb : ∀ i κ ω, (1 + N) * lam * ct i κ ω ≤ et i κ ω * pt i κ ω := by
    intro i κ ω
    by_cases h : ω ∈ att i κ
    · have h1 : ct i κ ω ≤ et i κ ω * pt i κ ω / ((1 + N) * lam) := by
        simp only [hct, if_pos h]; exact min_le_right _ _
      rw [le_div_iff₀ hMpos] at h1
      linarith
    · have h1 : ct i κ ω = 0 := by simp only [hct, if_neg h]
      have h2 : et i κ ω = 0 := by simp only [het, Set.indicator_of_notMem h]
      rw [h1, h2]; simp
  have hmean' : ∀ i κ, μ[(att i κ).indicator (fun ω => γ + (1 - γ) * αb i κ ω) | ℱ κ] =ᵐ[μ]
      (att i κ).indicator (pt i κ) := by
    intro i κ
    refine (hmean i κ).trans (hgood.mono fun ω hω => ?_)
    by_cases h : ω ∈ att i κ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp only [hpt, if_pos h, Set.indicator_of_mem h]
      exact (min_eq_left (hω i κ h)).symm
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have hgm : ∀ κ, ℱ κ ⊔ 𝒯 κ ≤ m0 := fun κ => sup_le (ℱ.le κ) ((h𝒯 κ).trans (ℱ.le (κ + 1)))
  set Dt : ℕ → Ω → ℝ := fun κ ω => ∑ i, (if ω ∈ att i κ then
      ct i κ ω * (1 - I i κ ω / ((1 - et i κ ω) * pt i κ ω)) else 0) with hDt
  have hDm : ∀ κ, Measurable[ℱ (κ + 1)] (Dt κ) := by
    intro κ
    have hmo : ℱ κ ≤ ℱ (κ + 1) := ℱ.mono κ.le_succ
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (hmo _ (hatt i κ))
      (((hctm i κ).mono hmo le_rfl).mul (measurable_const.sub ((hIm i κ).div
        ((measurable_const.sub ((hetm i κ).mono hmo le_rfl)).mul ((hptm i κ).mono hmo le_rfl)))))
      measurable_const
  have hDb : ∀ κ ω, lam * Dt κ ω ≤ (Fintype.card ι : ℝ) := by
    intro κ ω
    simp only [hDt]
    rw [Finset.mul_sum]
    calc ∑ i, lam * (if ω ∈ att i κ then
          ct i κ ω * (1 - I i κ ω / ((1 - et i κ ω) * pt i κ ω)) else 0)
        ≤ ∑ _i : ι, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h : ω ∈ att i κ
          · rw [if_pos h]
            have hI0 : 0 ≤ I i κ ω := by rcases hI01 i κ ω with h' | h' <;> rw [h'] <;> norm_num
            have hy : 0 ≤ I i κ ω / ((1 - et i κ ω) * pt i κ ω) :=
              div_nonneg hI0 (mul_nonneg (by linarith [(hetb i κ ω).2]) (hptb i κ ω).1.le)
            have ha : 0 ≤ lam * ct i κ ω := mul_nonneg hlam.le (hct0 i κ ω)
            have hb := hctb i κ ω
            have hNa : 0 ≤ N * (lam * ct i κ ω) := mul_nonneg hN ha
            have hep : et i κ ω * pt i κ ω ≤ 1 / 2 := by
              have := hetb i κ ω; have := hptb i κ ω; nlinarith
            have hay : 0 ≤ lam * ct i κ ω * (I i κ ω / ((1 - et i κ ω) * pt i κ ω)) :=
              mul_nonneg ha hy
            nlinarith
          · rw [if_neg h]; norm_num
      _ = (Fintype.card ι : ℝ) := by simp
  have hstep : ∀ κ (W : Ω → ℝ), Measurable[ℱ κ] W → (∀ ω, 0 ≤ W ω) → ∀ BW : ℝ,
      (∀ ω, W ω ≤ BW) → ∫ ω, W ω * Real.exp (lam * Dt κ ω) ∂μ ≤ ∫ ω, W ω ∂μ := by
    intro κ W hWm hW0 BW hWb
    exact core_step_i (m := ℱ κ) (g := ℱ κ ⊔ 𝒯 κ) le_sup_left (hgm κ) (fun i => att i κ)
      (fun i => hatt i κ) (fun i => I i κ) (fun i => αb i κ) (fun i ω => hI01 i κ ω)
      (fun i => (hIm i κ).mono (ℱ.le _) le_rfl) (fun i => hαm i κ) (fun i ω => hα01 i κ ω)
      γ N hγ hN (fun ω => hαpos κ ω) (fun J b => hind κ J b) (fun i => pt i κ) (fun i => et i κ)
      (fun i => ct i κ) (fun i => hptm i κ) (fun i => hetm i κ) (fun i => hctm i κ)
      (fun i ω => hptb i κ ω) (fun i ω => hetb i κ ω) (fun i ω => hct0 i κ ω) lam hlam
      (fun i ω => hctb i κ ω) (fun i => hmean' i κ) W hWm hW0 BW hWb
  have hmk := final_markov μ ℱ Dt lam hlam hDm _ hDb hstep K δ' hδ
  refine le_trans (measure_mono_ae (hgood.mono fun ω hω => ?_)) hmk
  intro hmem
  change _ < _ at hmem
  change _ < _
  refine lt_of_lt_of_eq hmem ?_
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ω ∈ att i κ
  · rw [Set.indicator_of_mem h, if_pos h]
    have h1 : et i κ ω = ε i ω := by simp only [het, Set.indicator_of_mem h]
    have h2 : pt i κ ω = pr i ω := by
      simp only [hpt, if_pos h, Set.indicator_of_mem h]; exact min_eq_left (hω i κ h)
    have h3 : ct i κ ω = c i κ ω := by
      simp only [hct, if_pos h]
      rw [h1, h2]
      apply min_eq_left
      rw [le_div_iff₀ hMpos]
      linarith [hcond i κ ω h]
    rw [h1, h2, h3]
  · rw [Set.indicator_of_notMem h, if_neg h]

end A8aux

namespace A8aux

open Classical in
lemma part_ii {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (𝒯 : ℕ → MeasurableSpace Ω) (h𝒯 : ∀ κ, 𝒯 κ ≤ ℱ (κ + 1))
    {ι : Type*} [Fintype ι] (K : ℕ) (γ ν H : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (att : ι → ℕ → Set Ω) (hatt : ∀ i κ, MeasurableSet[ℱ κ] (att i κ))
    (I : ι → ℕ → Ω → ℝ) (hI01 : ∀ i κ ω, I i κ ω = 0 ∨ I i κ ω = 1)
    (hIm : ∀ i κ, Measurable[ℱ (κ + 1)] (I i κ))
    (αb : ι → ℕ → Ω → ℝ) (hαm : ∀ i κ, Measurable[ℱ κ ⊔ 𝒯 κ] (αb i κ))
    (hα01 : ∀ i κ ω, 0 ≤ αb i κ ω ∧ αb i κ ω ≤ 1)
    (hαpos : ∀ κ ω,
      ((Finset.univ.filter (fun i => ω ∈ att i κ ∧ 0 < αb i κ ω)).card : ℝ) ≤ ν * H)
    (hind : ∀ κ (J : Finset ι) (b : ι → Bool),
      μ[(⋂ i ∈ J, att i κ).indicator
          (fun ω => ∏ i ∈ J, if b i = true then I i κ ω else 1 - I i κ ω) | ℱ κ ⊔ 𝒯 κ] =ᵐ[μ]
        (⋂ i ∈ J, att i κ).indicator (fun ω => ∏ i ∈ J,
          if b i = true then γ + (1 - γ) * αb i κ ω else 1 - (γ + (1 - γ) * αb i κ ω)))
    (pr : ι → Ω → ℝ) (hp : ∀ i ω, 0 < pr i ω)
    (hmean : ∀ i κ, μ[(att i κ).indicator (fun ω => γ + (1 - γ) * αb i κ ω) | ℱ κ] =ᵐ[μ]
      (att i κ).indicator (pr i))
    (ε : ι → Ω → ℝ) (hε : ∀ i ω, 0 ≤ ε i ω ∧ ε i ω ≤ 1 / 2)
    (hpε : ∀ i κ, Measurable[ℱ κ] ((att i κ).indicator (pr i)) ∧
      Measurable[ℱ κ] ((att i κ).indicator (ε i)))
    (c : ι → ℕ → Ω → ℝ) (hc0 : ∀ i κ ω, 0 ≤ c i κ ω) (hcm : ∀ i κ, Measurable[ℱ κ] (c i κ))
    (lam δ' : ℝ) (hlam : 0 < lam) (hδ : 0 < δ')
    (hcond : ∀ i κ ω, ω ∈ att i κ → (1 + 4 * ν * H) * lam * c i κ ω ≤ ε i ω * pr i ω) :
    μ {ω | Real.log (1 / δ') / lam < ∑ κ ∈ Finset.range K, ∑ i, (att i κ).indicator
          (fun ω => c i κ ω * (I i κ ω / ((1 + ε i ω) * pr i ω) - 1)) ω} ≤ ENNReal.ofReal δ' := by
  have hcond' : ∀ i κ ω, ω ∈ att i κ → (1 + 4 * (ν * H)) * lam * c i κ ω ≤ ε i ω * pr i ω :=
    fun i κ ω h => by
      calc (1 + 4 * (ν * H)) * lam * c i κ ω = (1 + 4 * ν * H) * lam * c i κ ω := by ring
        _ ≤ ε i ω * pr i ω := hcond i κ ω h
  have hN : 0 ≤ ν * H := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact le_trans (Nat.cast_nonneg _) (hαpos 0 ω)
  have hgood := pr_le_one_ae μ ℱ 𝒯 h𝒯 γ hγ att hatt αb hαm hα01 pr hmean
  set N := ν * H with hNdef
  have hMpos : 0 < (1 + 4 * N) * lam := by positivity
  set pt : ι → ℕ → Ω → ℝ := fun i κ ω =>
    if ω ∈ att i κ then min ((att i κ).indicator (pr i) ω) 1 else 1 with hpt
  set et : ι → ℕ → Ω → ℝ := fun i κ ω => (att i κ).indicator (ε i) ω with het
  set ct : ι → ℕ → Ω → ℝ := fun i κ ω =>
    if ω ∈ att i κ then min (c i κ ω) (et i κ ω * pt i κ ω / ((1 + 4 * N) * lam)) else 0 with hct
  have hptm : ∀ i κ, Measurable[ℱ κ] (pt i κ) := fun i κ =>
    Measurable.ite (hatt i κ) (((hpε i κ).1).min measurable_const) measurable_const
  have hetm : ∀ i κ, Measurable[ℱ κ] (et i κ) := fun i κ => (hpε i κ).2
  have hctm : ∀ i κ, Measurable[ℱ κ] (ct i κ) := fun i κ =>
    Measurable.ite (hatt i κ) ((hcm i κ).min (((hetm i κ).mul (hptm i κ)).div_const _))
      measurable_const
  have hptb : ∀ i κ ω, 0 < pt i κ ω ∧ pt i κ ω ≤ 1 := by
    intro i κ ω
    by_cases h : ω ∈ att i κ
    · simp only [hpt, if_pos h, Set.indicator_of_mem h]
      exact ⟨lt_min (hp i ω) one_pos, min_le_right _ _⟩
    · simp only [hpt, if_neg h]; norm_num
  have hetb : ∀ i κ ω, 0 ≤ et i κ ω ∧ et i κ ω ≤ 1 / 2 := by
    intro i κ ω
    by_cases h : ω ∈ att i κ
    · simp only [het, Set.indicator_of_mem h]; exact hε i ω
    · simp only [het, Set.indicator_of_notMem h]; norm_num
  have hct0 : ∀ i κ ω, 0 ≤ ct i κ ω := by
    intro i κ ω
    by_cases h : ω ∈ att i κ
    · simp only [hct, if_pos h]
      exact le_min (hc0 i κ ω)
        (div_nonneg (mul_nonneg (hetb i κ ω).1 (hptb i κ ω).1.le) hMpos.le)
    · simp only [hct, if_neg h]; exact le_rfl
  have hctb : ∀ i κ ω, (1 + 4 * N) * lam * ct i κ ω ≤ et i κ ω * pt i κ ω := by
    intro i κ ω
    by_cases h : ω ∈ att i κ
    · have h1 : ct i κ ω ≤ et i κ ω * pt i κ ω / ((1 + 4 * N) * lam) := by
        simp only [hct, if_pos h]; exact min_le_right _ _
      rw [le_div_iff₀ hMpos] at h1
      linarith
    · have h1 : ct i κ ω = 0 := by simp only [hct, if_neg h]
      have h2 : et i κ ω = 0 := by simp only [het, Set.indicator_of_notMem h]
      rw [h1, h2]; simp
  have hmean' : ∀ i κ, μ[(att i κ).indicator (fun ω => γ + (1 - γ) * αb i κ ω) | ℱ κ] =ᵐ[μ]
      (att i κ).indicator (pt i κ) := by
    intro i κ
    refine (hmean i κ).trans (hgood.mono fun ω hω => ?_)
    by_cases h : ω ∈ att i κ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp only [hpt, if_pos h, Set.indicator_of_mem h]
      exact (min_eq_left (hω i κ h)).symm
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have hgm : ∀ κ, ℱ κ ⊔ 𝒯 κ ≤ m0 := fun κ => sup_le (ℱ.le κ) ((h𝒯 κ).trans (ℱ.le (κ + 1)))
  set Dt : ℕ → Ω → ℝ := fun κ ω => ∑ i, (if ω ∈ att i κ then
      ct i κ ω * (I i κ ω / ((1 + et i κ ω) * pt i κ ω) - 1) else 0) with hDt
  have hDm : ∀ κ, Measurable[ℱ (κ + 1)] (Dt κ) := by
    intro κ
    have hmo : ℱ κ ≤ ℱ (κ + 1) := ℱ.mono κ.le_succ
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (hmo _ (hatt i κ))
      (((hctm i κ).mono hmo le_rfl).mul (((hIm i κ).div
        ((measurable_const.add ((hetm i κ).mono hmo le_rfl)).mul ((hptm i κ).mono hmo le_rfl))).sub
          measurable_const))
      measurable_const
  have hDb : ∀ κ ω, lam * Dt κ ω ≤ (Fintype.card ι : ℝ) := by
    intro κ ω
    simp only [hDt]
    rw [Finset.mul_sum]
    calc ∑ i, lam * (if ω ∈ att i κ then
          ct i κ ω * (I i κ ω / ((1 + et i κ ω) * pt i κ ω) - 1) else 0)
        ≤ ∑ _i : ι, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h : ω ∈ att i κ
          · rw [if_pos h]
            have hI0 : 0 ≤ I i κ ω := by rcases hI01 i κ ω with h' | h' <;> rw [h'] <;> norm_num
            have hI1 : I i κ ω ≤ 1 := by rcases hI01 i κ ω with h' | h' <;> rw [h'] <;> norm_num
            have hp0 := (hptb i κ ω).1
            have he := hetb i κ ω
            have hden : 0 < (1 + et i κ ω) * pt i κ ω := mul_pos (by linarith) hp0
            have hy0 : 0 ≤ I i κ ω / ((1 + et i κ ω) * pt i κ ω) := div_nonneg hI0 hden.le
            have hypt : I i κ ω / ((1 + et i κ ω) * pt i κ ω) * pt i κ ω ≤ 1 := by
              rw [div_mul_eq_mul_div, div_le_one hden]; nlinarith
            have ha : 0 ≤ lam * ct i κ ω := mul_nonneg hlam.le (hct0 i κ ω)
            have hb := hctb i κ ω
            have hNa : 0 ≤ 4 * N * (lam * ct i κ ω) := mul_nonneg (by linarith) ha
            have hep : et i κ ω * pt i κ ω ≤ pt i κ ω / 2 := by
              nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 - et i κ ω) hp0.le]
            have hale : lam * ct i κ ω ≤ pt i κ ω / 2 := by nlinarith
            have hay : lam * ct i κ ω * (I i κ ω / ((1 + et i κ ω) * pt i κ ω)) ≤
                pt i κ ω / 2 * (I i κ ω / ((1 + et i κ ω) * pt i κ ω)) :=
              mul_le_mul_of_nonneg_right hale hy0
            nlinarith
          · rw [if_neg h]; norm_num
      _ = (Fintype.card ι : ℝ) := by simp
  have hstep : ∀ κ (W : Ω → ℝ), Measurable[ℱ κ] W → (∀ ω, 0 ≤ W ω) → ∀ BW : ℝ,
      (∀ ω, W ω ≤ BW) → ∫ ω, W ω * Real.exp (lam * Dt κ ω) ∂μ ≤ ∫ ω, W ω ∂μ := by
    intro κ W hWm hW0 BW hWb
    exact core_step_ii (m := ℱ κ) (g := ℱ κ ⊔ 𝒯 κ) le_sup_left (hgm κ) (fun i => att i κ)
      (fun i => hatt i κ) (fun i => I i κ) (fun i => αb i κ) (fun i ω => hI01 i κ ω)
      (fun i => (hIm i κ).mono (ℱ.le _) le_rfl) (fun i => hαm i κ) (fun i ω => hα01 i κ ω)
      γ N hγ hN (fun ω => hαpos κ ω) (fun J b => hind κ J b) (fun i => pt i κ) (fun i => et i κ)
      (fun i => ct i κ) (fun i => hptm i κ) (fun i => hetm i κ) (fun i => hctm i κ)
      (fun i ω => hptb i κ ω) (fun i ω => hetb i κ ω) (fun i ω => hct0 i κ ω) lam hlam
      (fun i ω => hctb i κ ω) (fun i => hmean' i κ) W hWm hW0 BW hWb
  have hmk := final_markov μ ℱ Dt lam hlam hDm _ hDb hstep K δ' hδ
  refine le_trans (measure_mono_ae (hgood.mono fun ω hω => ?_)) hmk
  intro hmem
  change _ < _ at hmem
  change _ < _
  refine lt_of_lt_of_eq hmem ?_
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ω ∈ att i κ
  · rw [Set.indicator_of_mem h, if_pos h]
    have h1 : et i κ ω = ε i ω := by simp only [het, Set.indicator_of_mem h]
    have h2 : pt i κ ω = pr i ω := by
      simp only [hpt, if_pos h, Set.indicator_of_mem h]; exact min_eq_left (hω i κ h)
    have h3 : ct i κ ω = c i κ ω := by
      simp only [hct, if_pos h]
      rw [h1, h2]
      apply min_eq_left
      rw [le_div_iff₀ hMpos]
      linarith [hcond' i κ ω h]
    rw [h1, h2, h3]
  · rw [Set.indicator_of_notMem h, if_neg h]

end A8aux

open Classical in
theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (𝒯 : ℕ → MeasurableSpace Ω) (h𝒯 : ∀ κ, 𝒯 κ ≤ ℱ (κ + 1))
    {ι : Type*} [Fintype ι] (K : ℕ) (γ ν H : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (att : ι → ℕ → Set Ω) (hatt : ∀ i κ, MeasurableSet[ℱ κ] (att i κ))
    (I : ι → ℕ → Ω → ℝ) (hI01 : ∀ i κ ω, I i κ ω = 0 ∨ I i κ ω = 1)
    (hIm : ∀ i κ, Measurable[ℱ (κ + 1)] (I i κ))
    (αb : ι → ℕ → Ω → ℝ) (hαm : ∀ i κ, Measurable[ℱ κ ⊔ 𝒯 κ] (αb i κ))
    (hα01 : ∀ i κ ω, 0 ≤ αb i κ ω ∧ αb i κ ω ≤ 1)
    (hαpos : ∀ κ ω,
      ((Finset.univ.filter (fun i => ω ∈ att i κ ∧ 0 < αb i κ ω)).card : ℝ) ≤ ν * H)
    (hind : ∀ κ (J : Finset ι) (b : ι → Bool),
      μ[(⋂ i ∈ J, att i κ).indicator
          (fun ω => ∏ i ∈ J, if b i = true then I i κ ω else 1 - I i κ ω) | ℱ κ ⊔ 𝒯 κ] =ᵐ[μ]
        (⋂ i ∈ J, att i κ).indicator (fun ω => ∏ i ∈ J,
          if b i = true then γ + (1 - γ) * αb i κ ω else 1 - (γ + (1 - γ) * αb i κ ω)))
    (pr : ι → Ω → ℝ) (hp : ∀ i ω, 0 < pr i ω)
    (hmean : ∀ i κ, μ[(att i κ).indicator (fun ω => γ + (1 - γ) * αb i κ ω) | ℱ κ] =ᵐ[μ]
      (att i κ).indicator (pr i))
    (ε : ι → Ω → ℝ) (hε : ∀ i ω, 0 ≤ ε i ω ∧ ε i ω ≤ 1 / 2)
    (hpε : ∀ i κ, Measurable[ℱ κ] ((att i κ).indicator (pr i)) ∧
      Measurable[ℱ κ] ((att i κ).indicator (ε i)))
    (c : ι → ℕ → Ω → ℝ) (hc0 : ∀ i κ ω, 0 ≤ c i κ ω) (hcm : ∀ i κ, Measurable[ℱ κ] (c i κ))
    (lam δ' : ℝ) (hlam : 0 < lam) (hδ : 0 < δ') (hδ1 : δ' < 1) :
    ((∀ i κ ω, ω ∈ att i κ → (1 + ν * H) * lam * c i κ ω ≤ ε i ω * pr i ω) →
      μ {ω | Real.log (1 / δ') / lam < ∑ κ ∈ Finset.range K, ∑ i, (att i κ).indicator
          (fun ω => c i κ ω * (1 - I i κ ω / ((1 - ε i ω) * pr i ω))) ω} ≤ ENNReal.ofReal δ') ∧
    ((∀ i κ ω, ω ∈ att i κ → (1 + 4 * ν * H) * lam * c i κ ω ≤ ε i ω * pr i ω) →
      μ {ω | Real.log (1 / δ') / lam < ∑ κ ∈ Finset.range K, ∑ i, (att i κ).indicator
          (fun ω => c i κ ω * (I i κ ω / ((1 + ε i ω) * pr i ω) - 1)) ω} ≤ ENNReal.ofReal δ') := by
  exact ⟨fun h => A8aux.part_i μ ℱ 𝒯 h𝒯 K γ ν H hγ att hatt I hI01 hIm αb hαm hα01 hαpos hind pr hp
      hmean ε hε hpε c hc0 hcm lam δ' hlam hδ h,
    fun h => A8aux.part_ii μ ℱ 𝒯 h𝒯 K γ ν H hγ att hatt I hI01 hIm αb hαm hα01 hαpos hind pr hp
      hmean ε hε hpε c hc0 hcm lam δ' hlam hδ h⟩
