-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:36:28.337988+00:00
-- url     : https://prove2.me/submissions/b564e445-d7a1-47f1-ab36-0585350b4e24

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace L81

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma intg_bdd {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ (fun ω => by simpa [Real.norm_eq_abs] using h ω))

/-- Moments of a sum of independent, bounded, centered variables. -/
lemma moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℝ) (c : ι → ℝ) (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hb : ∀ i ω, |X i ω| ≤ c i) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, X i ω) ∂μ = 0 ∧
    ∫ ω, (∑ i ∈ s, X i ω)^2 ∂μ = ∑ i ∈ s, ∫ ω, (X i ω)^2 ∂μ ∧
    ∫ ω, (∑ i ∈ s, X i ω)^4 ∂μ ≤
      3 * (∑ i ∈ s, ∫ ω, (X i ω)^2 ∂μ)^2 + ∑ i ∈ s, ∫ ω, (X i ω)^4 ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj IH =>
    obtain ⟨I1, I2, I4⟩ := IH
    set Y : Ω → ℝ := fun ω => ∑ i ∈ s, X i ω with hYdef
    set Z : Ω → ℝ := X j with hZdef
    have hYm : Measurable Y := Finset.measurable_sum _ (fun i _ => hXm i)
    have hZm : Measurable Z := hXm j
    have hYb : ∀ ω, |Y ω| ≤ ∑ i ∈ s, c i := fun ω =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hb i ω))
    have hZb : ∀ ω, |Z ω| ≤ c j := hb j
    have hind' : IndepFun Z Y μ := by
      have h := hind.indepFun_finsetSum_of_notMem hXm hj
      have hfun : (∑ i ∈ s, X i) = Y := by
        funext ω; simp [hYdef, Finset.sum_apply]
      rw [hfun] at h
      exact h.symm
    have hprod : ∀ k l : ℕ, ∫ ω, (Z ω)^k * (Y ω)^l ∂μ =
        (∫ ω, (Z ω)^k ∂μ) * (∫ ω, (Y ω)^l ∂μ) := by
      intro k l
      exact hind'.integral_fun_comp_mul_comp (f := fun z => z^k) (g := fun y => y^l)
        hZm.aemeasurable hYm.aemeasurable
        (continuous_pow k).aestronglyMeasurable (continuous_pow l).aestronglyMeasurable
    have hintg : ∀ k l : ℕ, Integrable (fun ω => (Z ω)^k * (Y ω)^l) μ := by
      intro k l
      refine intg_bdd ((hZm.pow_const k).mul (hYm.pow_const l)) ((c j)^k * (∑ i ∈ s, c i)^l) ?_
      intro ω
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hZb ω) k)
        (pow_le_pow_left₀ (abs_nonneg _) (hYb ω) l) (by positivity)
        ((abs_nonneg _).trans (hZb ω) |> fun h => pow_nonneg h k)
    have hsplit : ∀ ω, (∑ i ∈ insert j s, X i ω) = Z ω + Y ω := by
      intro ω; simp [Finset.sum_insert hj, hYdef, hZdef]
    -- general binomial expansion of the integral
    have hexp : ∀ n : ℕ, ∫ ω, (Z ω + Y ω)^n ∂μ =
        ∑ k ∈ Finset.range (n+1), (∫ ω, (Z ω)^k ∂μ) * (∫ ω, (Y ω)^(n-k) ∂μ) * (n.choose k) := by
      intro n
      simp_rw [add_pow]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [integral_mul_const, hprod]
      · intro k _
        exact (hintg k (n-k)).mul_const _
    have hZ0 : ∫ ω, Z ω ∂μ = 0 := h0 j
    have hY0 : ∫ ω, Y ω ∂μ = 0 := I1
    have hY2 : ∫ ω, (Y ω)^2 ∂μ = ∑ i ∈ s, ∫ ω, (X i ω)^2 ∂μ := I2
    simp_rw [hsplit]
    refine ⟨?_, ?_, ?_⟩
    · have := hexp 1
      simp only [pow_one] at this
      rw [this]; simp [Finset.sum_range_succ, hZ0, hY0]
    · rw [hexp 2, Finset.sum_insert hj]
      simp [Finset.sum_range_succ, hZ0, hY0, hY2]
      ring
    · rw [hexp 4, Finset.sum_insert hj, Finset.sum_insert hj]
      simp [Finset.sum_range_succ, hZ0, hY0, hY2, Nat.choose]
      have e2 : ∫ ω, (Z ω)^2 ∂μ = ∫ ω, (X j ω)^2 ∂μ := rfl
      have e4 : ∫ ω, (Z ω)^4 ∂μ = ∫ ω, (X j ω)^4 ∂μ := rfl
      have eY : ∫ ω, (Y ω)^4 ∂μ = ∫ ω, (∑ i ∈ s, X i ω)^4 ∂μ := rfl
      rw [e2, e4, eY]
      have hZ2 : 0 ≤ ∫ ω, (X j ω)^2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
      have hs2 : 0 ≤ ∑ i ∈ s, ∫ ω, (X i ω)^2 ∂μ :=
        Finset.sum_nonneg (fun i _ => integral_nonneg (fun ω => sq_nonneg _))
      nlinarith [I4]

/-- The removal step of Lemma 8.1, as an existence statement. -/
lemma exists_split {ι : Type*} [Fintype ι] [DecidableEq ι] (a p : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hp0 : ∀ i, 0 ≤ p i) (hp : ∀ i, p i ≤ 3/4) :
    ∃ S : Finset ι, ∑ i ∈ Sᶜ, p i ≤ 1/2 ∧
      ((∑ i ∈ S, a i^2 * (p i * (1 - p i))) = 0 ∨
       (∑ i ∈ S, a i^2 * (p i * (1 - p i))) ≤ (∑ i ∈ Sᶜ, a i * p i)^2 ∨
       ∀ i ∈ S, a i^2 ≤ 16 * ∑ i ∈ S, a i^2 * (p i * (1 - p i))) := by
  have hv : ∀ i, 0 ≤ a i^2 * (p i * (1 - p i)) := fun i =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (hp0 i) (by linarith [hp i]))
  suffices H : ∀ S : Finset ι, (∀ i ∉ S, ∀ j ∈ S, a j ≤ a i) → ∑ i ∈ Sᶜ, p i ≤ 1/2 →
      ∃ S : Finset ι, ∑ i ∈ Sᶜ, p i ≤ 1/2 ∧
      ((∑ i ∈ S, a i^2 * (p i * (1 - p i))) = 0 ∨
       (∑ i ∈ S, a i^2 * (p i * (1 - p i))) ≤ (∑ i ∈ Sᶜ, a i * p i)^2 ∨
       ∀ i ∈ S, a i^2 ≤ 16 * ∑ i ∈ S, a i^2 * (p i * (1 - p i))) by
    exact H Finset.univ (fun i hi => absurd (Finset.mem_univ i) hi) (by simp)
  intro S
  induction S using Finset.strongInduction with
  | H S IH =>
  intro hord hsum
  by_cases hC : ((∑ i ∈ S, a i^2 * (p i * (1 - p i))) = 0 ∨
       (∑ i ∈ S, a i^2 * (p i * (1 - p i))) ≤ (∑ i ∈ Sᶜ, a i * p i)^2 ∨
       ∀ i ∈ S, a i^2 ≤ 16 * ∑ i ∈ S, a i^2 * (p i * (1 - p i)))
  · exact ⟨S, hsum, hC⟩
  push_neg at hC
  obtain ⟨hσ0, hA, ⟨i, hiS, hi⟩⟩ := hC
  set σ2 := ∑ i ∈ S, a i^2 * (p i * (1 - p i)) with hσ2
  set A := ∑ i ∈ Sᶜ, a i * p i with hAdef
  obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S a ⟨i, hiS⟩
  have hσpos : 0 < σ2 := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hv i)) (Ne.symm hσ0)
  have haj : 16 * σ2 < a j^2 := by
    have := hjmax i hiS
    nlinarith [ha i, ha j]
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun i _ => mul_nonneg (ha i).le (hp0 i))
  have hAj : A < a j / 4 := by
    by_contra h; push_neg at h
    nlinarith [ha j]
  have hAge : a j * ∑ i ∈ Sᶜ, p i ≤ A := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hkS : k ∉ S := Finset.mem_compl.mp hk
    exact mul_le_mul_of_nonneg_right (hord k hkS j hjS) (hp0 k)
  have hP : ∑ i ∈ Sᶜ, p i < 1/4 := by
    by_contra h; push_neg at h
    nlinarith [ha j]
  have hvj : a j^2 * (p j * (1 - p j)) ≤ σ2 :=
    Finset.single_le_sum (fun i _ => hv i) hjS
  have hpj : p j < 1/4 := by
    by_contra h; push_neg at h
    have h1 : 1/16 ≤ p j * (1 - p j) := by nlinarith [hp j]
    nlinarith [ha j, sq_nonneg (a j)]
  have hsub : S.erase j ⊂ S := Finset.erase_ssubset hjS
  refine IH (S.erase j) hsub ?_ ?_
  · intro k hk l hl
    have hlS : l ∈ S := Finset.mem_of_mem_erase hl
    by_cases hkj : k = j
    · subst hkj; exact hjmax l hlS
    · have hkS : k ∉ S := fun h => hk (Finset.mem_erase.mpr ⟨hkj, h⟩)
      exact hord k hkS l hlS
  · rw [Finset.compl_erase, Finset.sum_insert (fun h => (Finset.mem_compl.mp h) hjS)]
    linarith

lemma intg_comp {Y : Ω → ℝ} (hY : Measurable Y) (C : ℝ) (hC : ∀ ω, |Y ω| ≤ C)
    (g : ℝ → ℝ) (hg : Continuous g) : Integrable (fun ω => g (Y ω)) μ := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn
    hg.continuousOn
  refine intg_bdd (hg.measurable.comp hY) K (fun ω => ?_)
  have := hK (Y ω) ⟨by linarith [(abs_le.mp (hC ω)).1], (abs_le.mp (hC ω)).2⟩
  simpa [Real.norm_eq_abs] using this

/-- The fourth-moment step: `P(Y<0) ≥ 1/76`. -/
lemma neg_prob {Y : Ω → ℝ} (hY : Measurable Y) (C : ℝ) (hC : ∀ ω, |Y ω| ≤ C)
    (σ2 : ℝ) (hσ : 0 < σ2) (h1 : ∫ ω, Y ω ∂μ = 0) (h2 : ∫ ω, (Y ω)^2 ∂μ = σ2)
    (h4 : ∫ ω, (Y ω)^4 ∂μ ≤ 19 * σ2^2) :
    1/76 ≤ μ.real {ω | Y ω < 0} := by
  set m := ∫ ω, max (-Y ω) 0 ∂μ with hm
  have iY : Integrable Y μ := intg_bdd hY C hC
  have iY2 := intg_comp (μ := μ) hY C hC (fun y => y^2) (continuous_pow 2)
  have iY4 := intg_comp (μ := μ) hY C hC (fun y => y^4) (continuous_pow 4)
  have iA := intg_comp (μ := μ) hY C hC (fun y => |y|) continuous_abs
  have iN := intg_comp (μ := μ) hY C hC (fun y => max (-y) 0)
    (continuous_neg.max continuous_const)
  have habs : ∫ ω, |Y ω| ∂μ = 2 * m := by
    have : (fun ω => |Y ω|) = fun ω => Y ω + 2 * max (-Y ω) 0 := by
      funext ω
      rcases le_total 0 (Y ω) with h | h
      · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
    rw [this, integral_add iY (iN.const_mul 2), integral_const_mul]
    rw [h1, hm]; ring
  set t0 := Real.sqrt (19 * σ2) with ht0
  have ht0pos : 0 < t0 := Real.sqrt_pos.mpr (by linarith)
  have ht0sq : t0^2 = 19 * σ2 := Real.sq_sqrt (by linarith)
  -- pointwise y² ≤ (2/3) t0 |y| + y⁴/(3 t0²)
  have hpt : ∀ y : ℝ, y^2 ≤ (2/3) * t0 * |y| + y^4 / (3 * t0^2) := by
    intro y
    have ht2 : 0 < 3 * t0^2 := by positivity
    rw [← sub_nonneg]
    have key : (2/3) * t0 * |y| + y^4 / (3 * t0^2) - y^2 =
        |y| * (|y| - t0)^2 * (|y| + 2*t0) / (3 * t0^2) := by
      field_simp
      have : y^4 = |y|^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      have h2 : y^2 = |y|^2 := (sq_abs y).symm
      rw [this, h2]; ring
    rw [key]
    positivity
  have hint1' : ∫ ω, (Y ω)^2 ∂μ ≤ (2/3) * t0 * ∫ ω, |Y ω| ∂μ + 19 * σ2^2 / (3 * t0^2) := by
    calc ∫ ω, (Y ω)^2 ∂μ ≤ ∫ ω, ((2/3) * t0 * |Y ω| + (Y ω)^4 / (3 * t0^2)) ∂μ :=
          integral_mono iY2 ((iA.const_mul _).add (iY4.div_const _)) (fun ω => hpt (Y ω))
      _ = (2/3) * t0 * ∫ ω, |Y ω| ∂μ + (∫ ω, (Y ω)^4 ∂μ) / (3 * t0^2) := by
          rw [integral_add (iA.const_mul _) (iY4.div_const _), integral_const_mul,
            integral_div]
      _ ≤ (2/3) * t0 * ∫ ω, |Y ω| ∂μ + 19 * σ2^2 / (3 * t0^2) := by
          gcongr
  have hint1 : σ2 ≤ (2/3) * t0 * (2 * m) + 19 * σ2^2 / (3 * t0^2) := by
    rw [h2, habs] at hint1'; exact hint1'
  rw [ht0sq] at hint1
  have hfrac : 19 * σ2^2 / (3 * (19 * σ2)) = σ2 / 3 := by field_simp
  rw [hfrac] at hint1
  have hm_ge : σ2 / (2 * t0) ≤ m := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
  have hm2 : σ2 / 76 ≤ m^2 := by
    have : (σ2 / (2 * t0))^2 = σ2 / 76 := by
      rw [div_pow, mul_pow, ht0sq]; field_simp; norm_num
    rw [← this]; exact pow_le_pow_left₀ (by positivity) hm_ge 2
  -- second step: m ≤ λ P + σ2/(4λ)
  set P := μ.real {ω | Y ω < 0} with hP
  set lam := σ2 / (2 * m) with hlam
  have hlam_pos : 0 < lam := by positivity
  have hmeas : MeasurableSet {ω | Y ω < 0} := measurableSet_lt hY measurable_const
  have iInd : Integrable (fun ω => Set.indicator {ω | Y ω < 0} (fun _ => lam) ω) μ :=
    (integrable_const lam).indicator hmeas
  have hpt2 : ∀ ω, max (-Y ω) 0 ≤ Set.indicator {ω | Y ω < 0} (fun _ => lam) ω +
      (Y ω)^2 / (4 * lam) := by
    intro ω
    by_cases h : Y ω < 0
    · rw [Set.indicator_of_mem (by simpa using h), max_eq_left (by linarith)]
      rw [← sub_nonneg]
      have : lam + Y ω ^ 2 / (4 * lam) - -Y ω = (2*lam + Y ω)^2 / (4 * lam) := by
        field_simp; ring
      rw [this]; positivity
    · rw [Set.indicator_of_notMem (by simpa using h), max_eq_right (by linarith)]
      positivity
  have hint2 : m ≤ lam * P + σ2 / (4 * lam) := by
    calc m ≤ ∫ ω, (Set.indicator {ω | Y ω < 0} (fun _ => lam) ω + (Y ω)^2 / (4 * lam)) ∂μ :=
          integral_mono iN (iInd.add (iY2.div_const _)) hpt2
      _ = lam * P + σ2 / (4 * lam) := by
          rw [integral_add iInd (iY2.div_const _), integral_indicator_const _ hmeas,
            integral_div, h2, hP]
          simp [smul_eq_mul, mul_comm]
  have hσP : m^2 ≤ σ2 * P := by
    have h3 : lam * P + σ2 / (4 * lam) = σ2 * P / (2 * m) + m / 2 := by
      rw [hlam]; field_simp; ring
    rw [h3] at hint2
    have := mul_le_mul_of_nonneg_left hint2 (by positivity : (0:ℝ) ≤ 2 * m)
    have e : 2 * m * (σ2 * P / (2 * m) + m / 2) = σ2 * P + m^2 := by field_simp
    nlinarith
  have : σ2 / 76 ≤ σ2 * P := le_trans hm2 hσP
  nlinarith

/-- Lemma 8.1 (first clause) for variables that are everywhere `0` or `1`. -/
lemma core {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Ω → ℝ) (p a : ι → ℝ)
    (hB : ∀ i, Measurable (B i)) (hval : ∀ i ω, B i ω = 0 ∨ B i ω = 1)
    (hp : ∀ i, (μ {ω | B i ω = 1}).toReal = p i) (hind : iIndepFun B μ) (ha : ∀ i, 0 < a i)
    (hpos : 0 < ∑ i, a i^2 * (p i * (1 - p i))) (hp34 : ∀ i, p i ≤ 3/4) :
    1/152 ≤ μ.real {ω | ∑ i, a i * B i ω < ∑ i, a i * p i} := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i) ▸ ENNReal.toReal_nonneg
  have hmB1 : ∀ i, MeasurableSet {ω | B i ω = 1} := fun i => hB i (measurableSet_singleton 1)
  have hpr : ∀ i, μ.real {ω | B i ω = 1} = p i := fun i => by rw [measureReal_def, hp i]
  have hBint : ∀ i, Integrable (B i) μ := fun i =>
    intg_bdd (hB i) 1 (fun ω => by rcases hval i ω with h | h <;> simp [h])
  have hEB : ∀ i, ∫ ω, B i ω ∂μ = p i := by
    intro i
    have : B i = Set.indicator {ω | B i ω = 1} 1 := by
      funext ω; rcases hval i ω with h | h <;> simp [h]
    rw [this, integral_indicator_one (hmB1 i)]
    exact hpr i
  set X : ι → Ω → ℝ := fun i ω => a i * (B i ω - p i) with hXdef
  have hXm : ∀ i, Measurable (X i) := fun i =>
    measurable_const.mul ((hB i).sub measurable_const)
  have hXind : iIndepFun X μ :=
    hind.comp (fun i x => a i * (x - p i)) (fun i => by fun_prop)
  have hXb : ∀ i ω, |X i ω| ≤ a i := by
    intro i ω
    simp only [hXdef, abs_mul, abs_of_pos (ha i)]
    have : |B i ω - p i| ≤ 1 := by
      rcases hval i ω with h | h <;> rw [h, abs_le] <;> constructor <;> linarith [hp0 i, hp34 i]
    nlinarith [ha i, abs_nonneg (B i ω - p i)]
  have hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0 := by
    intro i
    simp only [hXdef]
    rw [integral_const_mul, integral_sub (hBint i) (integrable_const _), hEB i]
    simp
  have hX2 : ∀ i, ∫ ω, (X i ω)^2 ∂μ = a i^2 * (p i * (1 - p i)) := by
    intro i
    have hpt : ∀ ω, (X i ω)^2 = a i^2 * ((1 - 2 * p i) * B i ω + p i^2) := by
      intro ω; simp only [hXdef]
      rcases hval i ω with h | h <;> rw [h] <;> ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_add ((hBint i).const_mul _) (integrable_const _),
      integral_const_mul, hEB i]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hX4 : ∀ i, ∫ ω, (X i ω)^4 ∂μ ≤ a i^2 * ∫ ω, (X i ω)^2 ∂μ := by
    intro i
    rw [← integral_const_mul]
    refine integral_mono (intg_comp (hXm i) (a i) (hXb i) (fun y => y^4) (continuous_pow 4))
      ((intg_comp (hXm i) (a i) (hXb i) (fun y => y^2) (continuous_pow 2)).const_mul _)
      (fun ω => ?_)
    have h1 : (X i ω)^2 ≤ a i^2 := by
      have := hXb i ω
      nlinarith [abs_nonneg (X i ω), sq_abs (X i ω)]
    show (X i ω)^4 ≤ a i^2 * (X i ω)^2
    nlinarith [sq_nonneg (X i ω)]
  obtain ⟨S, hRsum, hcase⟩ := exists_split a p ha hp0 hp34
  set σ2 := ∑ i ∈ S, a i^2 * (p i * (1 - p i)) with hσ2
  set A := ∑ i ∈ Sᶜ, a i * p i with hAdef
  set Y : Ω → ℝ := fun ω => ∑ i ∈ S, X i ω with hYdef
  have hYm : Measurable Y := Finset.measurable_sum _ (fun i _ => hXm i)
  have hYb : ∀ ω, |Y ω| ≤ ∑ i ∈ S, a i := fun ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hXb i ω))
  obtain ⟨M1, M2, M4⟩ := moments X a hXm hXind hXb hX0 S
  have hY1 : ∫ ω, Y ω ∂μ = 0 := M1
  have hY2 : ∫ ω, (Y ω)^2 ∂μ = σ2 := by
    rw [show (∫ ω, (Y ω)^2 ∂μ) = ∫ ω, (∑ i ∈ S, X i ω)^2 ∂μ from rfl, M2]
    exact Finset.sum_congr rfl (fun i _ => hX2 i)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun i _ => mul_nonneg (ha i).le (hp0 i))
  have hv : ∀ i, 0 ≤ a i^2 * (p i * (1 - p i)) := fun i =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (hp0 i) (by linarith [hp34 i]))
  -- events
  set E := {ω | ∀ i ∈ Sᶜ, B i ω = 0} with hEdef
  set F := {ω | Y ω < A} with hFdef
  set T := {ω | ∑ i, a i * B i ω < ∑ i, a i * p i} with hTdef
  have hFm : MeasurableSet F := measurableSet_lt hYm measurable_const
  have hTm : MeasurableSet T := measurableSet_lt
    (Finset.measurable_sum _ (fun i _ => measurable_const.mul (hB i))) measurable_const
  have hET : E ∩ F ⊆ T := by
    rintro ω ⟨hE, hF⟩
    simp only [hTdef, Set.mem_setOf_eq]
    simp only [hFdef, Set.mem_setOf_eq, hYdef, hXdef] at hF
    rw [← Finset.sum_add_sum_compl S (fun i => a i * B i ω),
      ← Finset.sum_add_sum_compl S (fun i => a i * p i)]
    have h0 : ∑ i ∈ Sᶜ, a i * B i ω = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hE i hi, mul_zero])
    have h1 : ∑ i ∈ S, a i * (B i ω - p i) = ∑ i ∈ S, a i * B i ω - ∑ i ∈ S, a i * p i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h0, ← hAdef]; linarith
  have hEprob : 1/2 ≤ μ.real E := by
    have hEc : E = (⋃ i ∈ Sᶜ, {ω | B i ω = 1})ᶜ := by
      ext ω; simp only [hEdef, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro h i hi h1; rw [h i hi] at h1; norm_num at h1
      · intro h i hi; rcases hval i ω with h' | h'
        · exact h'
        · exact absurd h' (h i hi)
    have hUm : MeasurableSet (⋃ i ∈ Sᶜ, {ω | B i ω = 1}) :=
      Finset.measurableSet_biUnion _ (fun i _ => hmB1 i)
    rw [hEc, probReal_compl_eq_one_sub hUm]
    have := measureReal_biUnion_finset_le (μ := μ) Sᶜ (fun i => {ω | B i ω = 1})
    simp only [hpr] at this
    linarith
  have hindep : μ.real (E ∩ F) = μ.real E * μ.real F := by
    have hI := hind.indepFun_finset Sᶜ S disjoint_compl_left hB
    let sE : Set (↥Sᶜ → ℝ) := {x | ∀ i, x i = 0}
    let sF : Set (↥S → ℝ) := {x | ∑ i : ↥S, a i.1 * (x i - p i.1) < A}
    have hsE : MeasurableSet sE := by
      have : sE = ⋂ i, {x : ↥Sᶜ → ℝ | x i = 0} := by ext x; simp [sE]
      rw [this]
      exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (measurable_pi_apply i)
        measurable_const)
    have hsF : MeasurableSet sF := measurableSet_lt
      (Finset.measurable_sum _ (fun i _ => measurable_const.mul
        ((measurable_pi_apply i).sub measurable_const))) measurable_const
    have hE' : E = (fun ω (i : ↥Sᶜ) => B i ω) ⁻¹' sE := by
      ext ω; simp [hEdef, sE]
    have hF' : F = (fun ω (i : ↥S) => B i ω) ⁻¹' sF := by
      ext ω
      simp only [hFdef, hYdef, hXdef, Set.mem_setOf_eq, Set.mem_preimage, sF]
      rw [Finset.sum_coe_sort S (fun i => a i * (B i ω - p i))]
    have := hI.measure_inter_preimage_eq_mul sE sF hsE hsF
    rw [← hE', ← hF'] at this
    simp only [measureReal_def, this, ENNReal.toReal_mul]
  have hFprob : 1/76 ≤ μ.real F := by
    by_cases hI : σ2 ≤ A^2
    · have hApos : 0 < A := by
        by_contra hA; push_neg at hA
        have hA' : A = 0 := le_antisymm hA hA0
        have hσ0 : σ2 = 0 := le_antisymm (by rw [hA'] at hI; simpa using hI)
          (Finset.sum_nonneg (fun i _ => hv i))
        have hRz : ∀ i ∈ Sᶜ, a i * p i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ha i).le (hp0 i))).mp hA'
        have hRv : ∑ i ∈ Sᶜ, a i^2 * (p i * (1 - p i)) = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have := hRz i hi
          have hpi : p i = 0 := by
            rcases mul_eq_zero.mp this with h | h
            · exact absurd h (ha i).ne'
            · exact h
          rw [hpi]; ring
        have := Finset.sum_add_sum_compl S (fun i => a i^2 * (p i * (1 - p i)))
        rw [← hσ2, hσ0, hRv] at this
        linarith
      have iY : Integrable Y μ := intg_bdd hYm _ hYb
      have iYA : Integrable (fun ω => (Y ω + A)^2) μ :=
        intg_comp hYm _ hYb (fun y => (y + A)^2) (by fun_prop)
      have hint : ∫ ω, (Y ω + A)^2 ∂μ = σ2 + A^2 := by
        have hpt : (fun ω => (Y ω + A)^2) = fun ω => (Y ω)^2 + (2 * A * Y ω + A^2) := by
          funext ω; ring
        have i2 : Integrable (fun ω => 2 * A * Y ω + A^2) μ := (iY.const_mul _).add (integrable_const _)
        have i3 : Integrable (fun ω => 2 * A * Y ω) μ := iY.const_mul _
        rw [hpt, integral_add (intg_comp hYm _ hYb (fun y => y^2) (continuous_pow 2)) i2,
          integral_add i3 (integrable_const _), integral_const_mul, hY1, hY2]
        simp
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (ae_of_all _ (fun ω => sq_nonneg (Y ω + A))) iYA (4 * A^2)
      rw [hint] at hmk
      have hsub : {ω | A ≤ Y ω} ⊆ {ω | 4 * A^2 ≤ (Y ω + A)^2} := by
        intro ω h; simp only [Set.mem_setOf_eq] at h ⊢; nlinarith
      have hle : μ.real {ω | A ≤ Y ω} ≤ 1/2 := by
        have h1 := measureReal_mono (μ := μ) hsub
        have h2 : 4 * A^2 * μ.real {ω | A ≤ Y ω} ≤ 2 * A^2 := by
          calc 4 * A^2 * μ.real {ω | A ≤ Y ω}
              ≤ 4 * A^2 * μ.real {ω | 4 * A^2 ≤ (Y ω + A)^2} :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ σ2 + A^2 := hmk
            _ ≤ 2 * A^2 := by linarith
        have hA2 : 0 < A^2 := by positivity
        nlinarith
      have hFc : F = {ω | A ≤ Y ω}ᶜ := by ext ω; simp [hFdef, not_le]
      rw [hFc, probReal_compl_eq_one_sub (measurableSet_le measurable_const hYm)]
      linarith
    · have hσpos : 0 < σ2 := lt_of_le_of_lt (sq_nonneg A) (not_le.mp hI)
      have h16 : ∀ i ∈ S, a i^2 ≤ 16 * σ2 := by
        rcases hcase with h | h | h
        · exact absurd (h ▸ sq_nonneg A) hI
        · exact absurd h hI
        · exact h
      have hY4 : ∫ ω, (Y ω)^4 ∂μ ≤ 19 * σ2^2 := by
        have e : (∑ i ∈ S, ∫ ω, (X i ω)^2 ∂μ) = σ2 := Finset.sum_congr rfl (fun i _ => hX2 i)
        have h4 : ∑ i ∈ S, ∫ ω, (X i ω)^4 ∂μ ≤ 16 * σ2 * σ2 := by
          calc ∑ i ∈ S, ∫ ω, (X i ω)^4 ∂μ ≤ ∑ i ∈ S, a i^2 * ∫ ω, (X i ω)^2 ∂μ :=
                Finset.sum_le_sum (fun i _ => hX4 i)
            _ ≤ ∑ i ∈ S, 16 * σ2 * ∫ ω, (X i ω)^2 ∂μ :=
                Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (h16 i hi)
                  (integral_nonneg (fun ω => sq_nonneg _)))
            _ = 16 * σ2 * σ2 := by rw [← Finset.mul_sum, e]
        have : ∫ ω, (Y ω)^4 ∂μ = ∫ ω, (∑ i ∈ S, X i ω)^4 ∂μ := rfl
        rw [this]
        rw [e] at M4
        nlinarith
      have hneg := neg_prob hYm _ hYb σ2 hσpos hY1 hY2 hY4
      have hsub : {ω | Y ω < 0} ⊆ F := by
        intro ω h; simp only [Set.mem_setOf_eq, hFdef] at h ⊢; linarith
      exact le_trans hneg (measureReal_mono hsub)
  calc (1:ℝ)/152 = 1/2 * (1/76) := by norm_num
    _ ≤ μ.real E * μ.real F := mul_le_mul hEprob hFprob (by norm_num) measureReal_nonneg
    _ = μ.real (E ∩ F) := hindep.symm
    _ ≤ μ.real T := measureReal_mono hET

lemma var_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Ω → ℝ) (p a : ι → ℝ)
    (hB : ∀ i, Measurable (B i)) (hval : ∀ i ω, B i ω = 0 ∨ B i ω = 1)
    (hp : ∀ i, (μ {ω | B i ω = 1}).toReal = p i) (hind : iIndepFun B μ) :
    variance (fun ω => ∑ i, a i * B i ω) μ = ∑ i, a i^2 * (p i * (1 - p i)) := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i) ▸ ENNReal.toReal_nonneg
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    rw [← hp i]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hmB1 : ∀ i, MeasurableSet {ω | B i ω = 1} := fun i => hB i (measurableSet_singleton 1)
  have hpr : ∀ i, μ.real {ω | B i ω = 1} = p i := fun i => by rw [measureReal_def, hp i]
  have hBint : ∀ i, Integrable (B i) μ := fun i =>
    intg_bdd (hB i) 1 (fun ω => by rcases hval i ω with h | h <;> simp [h])
  have hEB : ∀ i, ∫ ω, B i ω ∂μ = p i := by
    intro i
    have : B i = Set.indicator {ω | B i ω = 1} 1 := by
      funext ω; rcases hval i ω with h | h <;> simp [h]
    rw [this, integral_indicator_one (hmB1 i)]
    exact hpr i
  set X : ι → Ω → ℝ := fun i ω => a i * (B i ω - p i) with hXdef
  have hXm : ∀ i, Measurable (X i) := fun i =>
    measurable_const.mul ((hB i).sub measurable_const)
  have hXind : iIndepFun X μ :=
    hind.comp (fun i x => a i * (x - p i)) (fun i => by fun_prop)
  have hXb : ∀ i ω, |X i ω| ≤ |a i| := by
    intro i ω
    simp only [hXdef, abs_mul]
    have : |B i ω - p i| ≤ 1 := by
      rcases hval i ω with h | h <;> rw [h, abs_le] <;> constructor <;> linarith [hp0 i, hp1 i]
    nlinarith [abs_nonneg (a i), abs_nonneg (B i ω - p i)]
  have hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0 := by
    intro i
    simp only [hXdef]
    rw [integral_const_mul, integral_sub (hBint i) (integrable_const _), hEB i]
    simp
  have hX2 : ∀ i, ∫ ω, (X i ω)^2 ∂μ = a i^2 * (p i * (1 - p i)) := by
    intro i
    have hpt : ∀ ω, (X i ω)^2 = a i^2 * ((1 - 2 * p i) * B i ω + p i^2) := by
      intro ω; simp only [hXdef]
      rcases hval i ω with h | h <;> rw [h] <;> ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_add ((hBint i).const_mul _) (integrable_const _),
      integral_const_mul, hEB i]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  obtain ⟨-, M2, -⟩ := moments X (fun i => |a i|) hXm hXind hXb hX0 Finset.univ
  have hm : Measurable (fun ω => ∑ i, a i * B i ω) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (hB i))
  rw [variance_eq_integral hm.aemeasurable]
  have hE : ∫ ω, (∑ i, a i * B i ω) ∂μ = ∑ i, a i * p i := by
    rw [integral_finsetSum _ (fun i _ => (hBint i).const_mul _)]
    exact Finset.sum_congr rfl (fun i _ => by rw [integral_const_mul, hEB i])
  rw [hE]
  have hpt : ∀ ω, (∑ i, a i * B i ω) - ∑ i, a i * p i = ∑ i, X i ω := by
    intro ω; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [hXdef]; ring)
  simp_rw [hpt]
  rw [M2]
  exact Finset.sum_congr rfl (fun i _ => hX2 i)

end L81

open L81 in
theorem solution {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ι → Ω → ℝ) (p a : ι → ℝ)
    (hB : ∀ i, Measurable (B i)) (hvalues : ∀ i, ∀ᵐ ω ∂μ, B i ω = 0 ∨ B i ω = 1)
    (hp : ∀ i, (μ {ω | B i ω = 1}).toReal = p i)
    (hind : iIndepFun B μ) (ha : ∀ i, 0 < a i)
    (hvar : 0 < variance (fun ω => ∑ i, a i*B i ω) μ) :
    ((∀ i, p i ≤ 3/4) →
      ENNReal.ofReal (1/152 : ℝ) ≤ μ {ω | (∑ i, a i*B i ω) < ∑ i, a i*p i}) ∧
    ((∀ i, 1/4 ≤ p i) →
      ENNReal.ofReal (1/152 : ℝ) ≤ μ {ω | (∑ i, a i*p i) < ∑ i, a i*B i ω}) := by
  classical
  let g : ℝ → ℝ := fun x => if x = 1 then 1 else 0
  have hg : Measurable g := Measurable.ite (measurableSet_singleton 1) measurable_const
    measurable_const
  set B' : ι → Ω → ℝ := fun i => g ∘ B i with hB'def
  have hB' : ∀ i, Measurable (B' i) := fun i => hg.comp (hB i)
  have hval' : ∀ i ω, B' i ω = 0 ∨ B' i ω = 1 := by
    intro i ω; simp only [hB'def, Function.comp, g]; split_ifs <;> simp
  have hset1 : ∀ i, {ω | B' i ω = 1} = {ω | B i ω = 1} := by
    intro i; ext ω; simp only [hB'def, Function.comp, g, Set.mem_setOf_eq]
    split_ifs with h <;> simp [h]
  have hp' : ∀ i, (μ {ω | B' i ω = 1}).toReal = p i := fun i => by rw [hset1 i, hp i]
  have hind' : iIndepFun B' μ := hind.comp (fun _ => g) (fun _ => hg)
  have hae : ∀ᵐ ω ∂μ, ∀ i, B' i ω = B i ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hvalues i] with ω h
    rcases h with h | h <;> simp [hB'def, Function.comp, g, h]
  have hvar' : variance (fun ω => ∑ i, a i * B' i ω) μ =
      variance (fun ω => ∑ i, a i * B i ω) μ := by
    apply variance_congr
    filter_upwards [hae] with ω h
    simp [h]
  have hpos : 0 < ∑ i, a i^2 * (p i * (1 - p i)) := by
    rw [← var_eq B' p a hB' hval' hp' hind', hvar']; exact hvar
  have hp01 : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i => by
    rw [← hp i]; exact ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  refine ⟨fun h34 => ?_, fun h14 => ?_⟩
  · have hc := core B' p a hB' hval' hp' hind' ha hpos h34
    have heq : μ {ω | (∑ i, a i * B i ω) < ∑ i, a i * p i} =
        μ {ω | (∑ i, a i * B' i ω) < ∑ i, a i * p i} := by
      apply measure_congr
      filter_upwards [hae] with ω h
      change ((∑ i, a i * B i ω) < ∑ i, a i * p i) = ((∑ i, a i * B' i ω) < ∑ i, a i * p i)
      rw [show (∑ i, a i * B' i ω) = ∑ i, a i * B i ω from
        Finset.sum_congr rfl (fun i _ => by rw [h i])]
    rw [heq, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hc
  · -- flip B ↦ 1 - B
    set C : ι → Ω → ℝ := fun i ω => 1 - B' i ω with hCdef
    have hC : ∀ i, Measurable (C i) := fun i => measurable_const.sub (hB' i)
    have hvalC : ∀ i ω, C i ω = 0 ∨ C i ω = 1 := by
      intro i ω; rcases hval' i ω with h | h <;> simp [hCdef, h]
    have hsetC : ∀ i, {ω | C i ω = 1} = {ω | B' i ω = 1}ᶜ := by
      intro i; ext ω; simp only [hCdef, Set.mem_setOf_eq, Set.mem_compl_iff]
      rcases hval' i ω with h | h <;> simp [h]
    have hmB1 : ∀ i, MeasurableSet {ω | B' i ω = 1} :=
      fun i => hB' i (measurableSet_singleton 1)
    have hpC : ∀ i, (μ {ω | C i ω = 1}).toReal = 1 - p i := by
      intro i
      rw [hsetC i, ← measureReal_def, probReal_compl_eq_one_sub (hmB1 i), measureReal_def, hp' i]
    have hindC : iIndepFun C μ := hind'.comp (fun _ x => 1 - x) (fun _ => by fun_prop)
    have hposC : 0 < ∑ i, a i^2 * ((1 - p i) * (1 - (1 - p i))) := by
      have : ∀ i, a i^2 * ((1 - p i) * (1 - (1 - p i))) = a i^2 * (p i * (1 - p i)) :=
        fun i => by ring
      simp_rw [this]; exact hpos
    have hc := core C (fun i => 1 - p i) a hC hvalC hpC hindC ha hposC
      (fun i => by linarith [h14 i])
    have heq : μ {ω | (∑ i, a i * p i) < ∑ i, a i * B i ω} =
        μ {ω | (∑ i, a i * C i ω) < ∑ i, a i * (1 - p i)} := by
      apply measure_congr
      filter_upwards [hae] with ω h
      have e1 : ∑ i, a i * C i ω = ∑ i, a i - ∑ i, a i * B i ω := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by simp only [hCdef, h i]; ring)
      have e2 : ∑ i, a i * (1 - p i) = ∑ i, a i - ∑ i, a i * p i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      change ((∑ i, a i * p i) < ∑ i, a i * B i ω) = ((∑ i, a i * C i ω) < ∑ i, a i * (1 - p i))
      rw [e1, e2]
      apply propext
      constructor <;> intro hh <;> linarith
    rw [heq, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hc
