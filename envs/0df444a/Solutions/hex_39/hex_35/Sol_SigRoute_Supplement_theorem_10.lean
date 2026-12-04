-- Prove2me | solution 1 for SigRoute.Supplement.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:24:10.849514+00:00
-- url     : https://prove2.me/submissions/24928d34-6610-49b2-b7c6-e12b91c5db4f

import Mathlib
import Definitions.hex_2b.hex_85.Def_SigRoute_IsRoutedRun
import Definitions.hex_c3.hex_a8.Def_SigRoute_Supplement_ArmComplete

open MeasureTheory ProbabilityTheory

namespace SigRoute.T10

lemma bern_hoeff (p x : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - p + p * Real.exp (-x) ≤ Real.exp (-p * x + x ^ 2 / 8) := by
  let ν : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]; simp⟩
  have hb : ∀ᵐ ω ∂ν, ω ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [ν, ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure (ae_dirac_iff measurableSet_Icc |>.2 (by simp)) _
    · exact Measure.ae_smul_measure (ae_dirac_iff measurableSet_Icc |>.2 (by simp)) _
  have h := (hasSubgaussianMGF_of_mem_Icc (X := id) measurable_id.aemeasurable hb).mgf_le (-x)
  have hmean : ν[id] = p := by
    simp only [ν]
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
    · simp [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - p), ENNReal.toReal_ofReal hp0]
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
  rw [hmean] at h
  have hmgf : mgf (fun ω => id ω - p) ν (-x) =
      (1 - p) * Real.exp (x * p) + p * Real.exp (-x * (1 - p)) := by
    simp only [mgf, ν]
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
    · simp [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - p), ENNReal.toReal_ofReal hp0]
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
  rw [hmgf] at h
  have hc : (((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by simp; norm_num
  rw [hc] at h
  have e1 : (1 - p) * Real.exp (x * p) + p * Real.exp (-x * (1 - p)) =
      Real.exp (x * p) * (1 - p + p * Real.exp (-x)) := by
    rw [show -x * (1 - p) = x * p + -x by ring, Real.exp_add]; ring
  rw [e1] at h
  have e2 : Real.exp (-p * x + x ^ 2 / 8) = Real.exp (1 / 4 * (-x) ^ 2 / 2) / Real.exp (x * p) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [e2, le_div_iff₀ (Real.exp_pos _)]
  linarith

lemma chord (s M y : ℝ) (hM : 0 < M) (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    Real.exp (-s * y) ≤ 1 - (1 - Real.exp (-s * M)) / M * y := by
  have ht0 : 0 ≤ y / M := div_nonneg hy0 hM.le
  have ht1 : y / M ≤ 1 := (div_le_one hM).2 hyM
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-s * M)) (by linarith : 0 ≤ 1 - y / M)
    ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have e : y / M * (-s * M) = -s * y := by field_simp
  rw [e] at h
  have e2 : 1 - y / M + y / M * Real.exp (-s * M) = 1 - (1 - Real.exp (-s * M)) / M * y := by
    field_simp; ring
  linarith

lemma condProb_bounds {Ω : Type*} {mF m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hF : mF ≤ m0) (E : Set Ω)
    (hE : MeasurableSet E) :
    ∀ᵐ ω ∂μ, condProb μ mF E ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hint : Integrable (E.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have h0 : 0 ≤ᵐ[μ] condProb μ mF E :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (by simp) ω)
  have h1 : condProb μ mF E ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    have := condExp_mono (m := mF) hint (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun ω => Set.indicator_le_self' (by simp) ω)
    rwa [condExp_const hF] at this
  filter_upwards [h0, h1] with ω a b using ⟨a, b⟩

lemma step {Ω : Type*} {mF mG m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hFG : mF ≤ mG) (hG : mG ≤ m0) (Y : Ω → ℝ) (hYm : Measurable Y) (M : ℝ) (hM : 0 < M)
    (hY : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ M) (c : ℝ) (hc : ∀ᵐ ω ∂μ, c ≤ μ[Y|mG] ω) (s : ℝ) (hs : 0 ≤ s) :
    μ[fun ω => Real.exp (-s * Y ω)|mF] ≤ᵐ[μ] fun _ => Real.exp (-s * c + s ^ 2 * M ^ 2 / 8) := by
  set k := (1 - Real.exp (-s * M)) / M with hk
  have hYi : Integrable Y μ := Integrable.of_mem_Icc 0 M hYm.aemeasurable (ae_of_all _ hY)
  have hEm : Measurable fun ω => Real.exp (-s * Y ω) := (measurable_const.mul hYm).exp
  have hEi : Integrable (fun ω => Real.exp (-s * Y ω)) μ := by
    refine Integrable.of_mem_Icc 0 1 hEm.aemeasurable (ae_of_all _ fun ω => ⟨(Real.exp_pos _).le, ?_⟩)
    rw [Real.exp_le_one_iff]; nlinarith [(hY ω).1]
  have hlin : Integrable (fun ω => 1 - k * Y ω) μ := (integrable_const 1).sub (hYi.const_mul k)
  have h1 : μ[fun ω => Real.exp (-s * Y ω)|mG] ≤ᵐ[μ] μ[fun ω => 1 - k * Y ω|mG] :=
    condExp_mono hEi hlin (ae_of_all _ fun ω => chord s M (Y ω) hM (hY ω).1 (hY ω).2)
  have h2 : μ[fun ω => 1 - k * Y ω|mG] =ᵐ[μ] fun ω => 1 - k * μ[Y|mG] ω := by
    have e : (fun ω => 1 - k * Y ω) = (fun _ => (1 : ℝ)) - k • Y := by
      funext ω; simp
    rw [e]
    filter_upwards [condExp_sub (m := mG) (integrable_const (1 : ℝ)) (hYi.smul k),
      condExp_smul (m := mG) (μ := μ) k Y] with ω a b
    rw [a, Pi.sub_apply, b, condExp_const hG]; simp
  have h3 : ∀ᵐ ω ∂μ, μ[Y|mG] ω ∈ Set.Icc 0 M := by
    have l : 0 ≤ᵐ[μ] μ[Y|mG] := condExp_nonneg (ae_of_all _ fun ω => (hY ω).1)
    have u : μ[Y|mG] ≤ᵐ[μ] fun _ => M := by
      have := condExp_mono (m := mG) hYi (integrable_const M) (ae_of_all _ fun ω => (hY ω).2)
      rwa [condExp_const hG] at this
    filter_upwards [l, u] with ω a b using ⟨a, b⟩
  have hGb : μ[fun ω => Real.exp (-s * Y ω)|mG] ≤ᵐ[μ]
      fun _ => Real.exp (-s * c + s ^ 2 * M ^ 2 / 8) := by
    filter_upwards [h1, h2, h3, hc] with ω a b d e
    refine a.trans ?_
    rw [b]
    set g := μ[Y|mG] ω
    have hp0 : 0 ≤ g / M := div_nonneg d.1 hM.le
    have hp1 : g / M ≤ 1 := (div_le_one hM).2 d.2
    have hb := bern_hoeff (g / M) (s * M) hp0 hp1
    have e1 : 1 - k * g = 1 - g / M + g / M * Real.exp (-(s * M)) := by
      rw [hk]; field_simp; ring
    have e2 : -(g / M) * (s * M) + (s * M) ^ 2 / 8 = -s * g + s ^ 2 * M ^ 2 / 8 := by
      field_simp
    rw [e1]
    refine hb.trans ?_
    rw [e2]
    exact Real.exp_le_exp.2 (by nlinarith)
  have ht := (condExp_condExp_of_le (f := fun ω => Real.exp (-s * Y ω)) (μ := μ) hFG hG).symm
  have hm := condExp_mono (m := mF) integrable_condExp (integrable_const _) hGb
  rw [condExp_const (hFG.trans hG)] at hm
  filter_upwards [ht, hm] with ω a b
  rw [a]; exact b

lemma chain {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) (hYm : ∀ j, Measurable[F (j + 1)] (Y j))
    (hY0 : ∀ j ω, 0 ≤ Y j ω) (s : ℝ) (hs : 0 ≤ s) (K : ℝ) (hK : 0 ≤ K) (N : ℕ)
    (hstep : ∀ j < N, μ[fun ω => Real.exp (-s * Y j ω)|F j] ≤ᵐ[μ] fun _ => K) :
    ∀ n ≤ N, ∫ ω, Real.exp (-s * ∑ j ∈ Finset.range n, Y j ω) ∂μ ≤ K ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hZm : Measurable[F n] fun ω => Real.exp (-s * ∑ j ∈ Finset.range n, Y j ω) := by
      refine (measurable_const.mul ?_).exp
      exact Finset.measurable_sum _ fun j hj =>
        (hYm j).mono (F.mono (by simp at hj; omega)) le_rfl
    have hZi : Integrable (fun ω => Real.exp (-s * ∑ j ∈ Finset.range n, Y j ω)) μ := by
      refine Integrable.of_mem_Icc 0 1 (hZm.mono (F.le n) le_rfl).aemeasurable
        (ae_of_all _ fun ω => ⟨(Real.exp_pos _).le, ?_⟩)
      rw [Real.exp_le_one_iff]
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range n) => hY0 j ω
      nlinarith
    have hEm : Measurable fun ω => Real.exp (-s * Y n ω) :=
      (measurable_const.mul ((hYm n).mono (F.le _) le_rfl)).exp
    have hEi : Integrable (fun ω => Real.exp (-s * Y n ω)) μ := by
      refine Integrable.of_mem_Icc 0 1 hEm.aemeasurable
        (ae_of_all _ fun ω => ⟨(Real.exp_pos _).le, ?_⟩)
      rw [Real.exp_le_one_iff]; nlinarith [hY0 n ω]
    have e : (fun ω => Real.exp (-s * ∑ j ∈ Finset.range (n + 1), Y j ω)) =
        (fun ω => Real.exp (-s * ∑ j ∈ Finset.range n, Y j ω)) *
          fun ω => Real.exp (-s * Y n ω) := by
      funext ω; simp only [Finset.sum_range_succ, Pi.mul_apply, ← Real.exp_add]; ring_nf
    rw [e]
    have hZE : Integrable ((fun ω => Real.exp (-s * ∑ j ∈ Finset.range n, Y j ω)) *
        fun ω => Real.exp (-s * Y n ω)) μ := by
      rw [← e]
      refine Integrable.of_mem_Icc 0 1 ?_ (ae_of_all _ fun ω => ⟨(Real.exp_pos _).le, ?_⟩)
      · refine (measurable_const.mul ?_).exp.aemeasurable
        exact Finset.measurable_sum _ fun j _ => (hYm j).mono (F.le _) le_rfl
      · rw [Real.exp_le_one_iff]
        have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (n + 1)) => hY0 j ω
        nlinarith
    rw [← integral_condExp (F.le n)]
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := F n) hZm.stronglyMeasurable hZE hEi
    have hle : μ[(fun ω => Real.exp (-s * ∑ j ∈ Finset.range n, Y j ω)) *
        fun ω => Real.exp (-s * Y n ω)|F n] ≤ᵐ[μ]
        fun ω => Real.exp (-s * ∑ j ∈ Finset.range n, Y j ω) * K := by
      filter_upwards [hpull, hstep n (by omega)] with ω a b
      rw [a, Pi.mul_apply]
      exact mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
    calc _ ≤ ∫ ω, Real.exp (-s * ∑ j ∈ Finset.range n, Y j ω) * K ∂μ :=
          integral_mono_ae integrable_condExp (hZi.mul_const K) hle
      _ = (∫ ω, Real.exp (-s * ∑ j ∈ Finset.range n, Y j ω) ∂μ) * K := integral_mul_const _ _
      _ ≤ K ^ n * K := by
          exact mul_le_mul_of_nonneg_right (ih (by omega)) hK
      _ = K ^ (n + 1) := by ring

end SigRoute.T10

open SigRoute SigRoute.Supplement SigRoute.T10 in
theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (G : ℕ → MeasurableSpace Ω)
    (ρ : ℕ → Ω → Arm) (a : ℕ → Ω → Bool) (hrun : IsRoutedRun F G ρ a)
    (u : Arm → ℝ) (hu : ∀ X, 0 < u X) (N : ℕ) (τ : ℝ) (δ : Arm → ℝ)
    (hHC : ArmComplete μ G ρ a N δ) :
    -- (i) the rejection bound
    (τ ≤ (N : ℝ) * (1 - max (δ Arm.A) (δ Arm.B)) * min (u Arm.A) (u Arm.B) →
      μ.real {ω | creditSum u ρ a N ω < τ}
        ≤ Real.exp (-2 * ((N : ℝ) * (1 - max (δ Arm.A) (δ Arm.B)) * min (u Arm.A) (u Arm.B) - τ) ^ 2
            / ((N : ℝ) * max (u Arm.A) (u Arm.B) ^ 2))) ∧
    -- (ii) perfect completeness: almost sure acceptance
    (δ Arm.A = 0 → δ Arm.B = 0 → τ ≤ (N : ℝ) * min (u Arm.A) (u Arm.B) →
      ∀ᵐ ω ∂μ, τ ≤ creditSum u ρ a N ω) := by
  have hGm : ∀ j, G j ≤ m := fun j => (hrun.G_le_F j).trans (F.le _)
  have hAm : ∀ j, MeasurableSet[F (j + 1)] {ω | a j ω = true} := fun j =>
    hrun.answer_measurable j (measurableSet_singleton true)
  have huρ : ∀ j, Measurable[G j] fun ω => u (ρ j ω) := fun j =>
    (measurable_of_countable u).comp (hrun.route_measurable j)
  have hYm : ∀ j, Measurable[F (j + 1)] (stepCredit u ρ a j) := fun j =>
    Measurable.ite (hAm j) ((huρ j).mono (hrun.G_le_F j) le_rfl) measurable_const
  set M := max (u Arm.A) (u Arm.B) with hMdef
  have hM : 0 < M := lt_max_of_lt_left (hu _)
  have hY : ∀ j ω, 0 ≤ stepCredit u ρ a j ω ∧ stepCredit u ρ a j ω ≤ M := by
    intro j ω
    unfold stepCredit
    split
    · refine ⟨(hu _).le, ?_⟩
      cases ρ j ω
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact ⟨le_rfl, hM.le⟩
  -- the indicator of acceptance and the split `Y_j = u_{ρ_j} · 1[a_j]`
  have hind : ∀ j, Integrable ({ω | a j ω = true}.indicator fun _ => (1 : ℝ)) μ := fun j =>
    (integrable_const (1 : ℝ)).indicator (F.le _ _ (hAm j))
  have hsplit : ∀ j, stepCredit u ρ a j =
      (fun ω => u (ρ j ω)) * {ω | a j ω = true}.indicator fun _ => (1 : ℝ) := by
    intro j; funext ω
    simp only [stepCredit, Pi.mul_apply, Set.indicator, Set.mem_ofPred_eq]
    split <;> simp
  constructor
  · intro hτ
    set c := (1 - max (δ Arm.A) (δ Arm.B)) * min (u Arm.A) (u Arm.B) with hcdef
    have hNc : (N : ℝ) * (1 - max (δ Arm.A) (δ Arm.B)) * min (u Arm.A) (u Arm.B) = N * c := by
      rw [hcdef]; ring
    rw [hNc] at hτ ⊢
    -- conditional mean of a round's credit given `G j`
    have hmean : ∀ j < N, ∀ᵐ ω ∂μ, c ≤ μ[stepCredit u ρ a j|G j] ω := by
      intro j hj
      have hYi : Integrable (stepCredit u ρ a j) μ :=
        Integrable.of_mem_Icc 0 M ((hYm j).mono (F.le _) le_rfl).aemeasurable
          (ae_of_all _ (hY j))
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := G j)
        (huρ j).stronglyMeasurable (by rw [← hsplit j]; exact hYi) (hind j)
      filter_upwards [hpull, hHC j hj,
        condProb_bounds μ (hGm j) {ω | a j ω = true} (F.le _ _ (hAm j))] with ω e h b
      rw [hsplit j, e, Pi.mul_apply]
      change c ≤ u (ρ j ω) * condProb μ (G j) {ω | a j ω = true} ω
      have hmn : 0 < min (u Arm.A) (u Arm.B) := lt_min (hu _) (hu _)
      have key : ∀ X : Arm, ρ j ω = X → c ≤ u X * condProb μ (G j) {ω | a j ω = true} ω := by
        intro X hX
        rw [hX] at h
        have hδ : δ X ≤ max (δ Arm.A) (δ Arm.B) := by
          cases X
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hu' : min (u Arm.A) (u Arm.B) ≤ u X := by
          cases X
          · exact min_le_left _ _
          · exact min_le_right _ _
        rw [hcdef]
        by_cases hD : 1 - max (δ Arm.A) (δ Arm.B) ≤ 0
        · nlinarith [b.1, hu X]
        · push Not at hD
          nlinarith [b.1, hu X]
      exact key _ rfl
    by_cases ht : N * c - τ = 0 ∨ N = 0
    · have : -2 * ((N : ℝ) * c - τ) ^ 2 / ((N : ℝ) * M ^ 2) = 0 := by
        rcases ht with h | h
        · rw [h]; simp
        · simp [h]
      rw [this, Real.exp_zero]
      exact measureReal_le_one
    push Not at ht
    obtain ⟨ht, hN⟩ := ht
    have htpos : 0 < N * c - τ := lt_of_le_of_ne (by linarith) (Ne.symm ht)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    set t := N * c - τ with htdef
    set s := 4 * t / (N * M ^ 2) with hsdef
    have hs : 0 < s := by positivity
    set K := Real.exp (-s * c + s ^ 2 * M ^ 2 / 8) with hKdef
    have hstep : ∀ j < N, μ[fun ω => Real.exp (-s * stepCredit u ρ a j ω)|F j] ≤ᵐ[μ]
        fun _ => K := fun j hj =>
      step μ (hrun.F_le_G j) (hGm j) _ ((hYm j).mono (F.le _) le_rfl) M hM (hY j) c
        (hmean j hj) s hs.le
    have hint := chain μ F (stepCredit u ρ a) hYm (fun j ω => (hY j ω).1) s hs.le K
      (Real.exp_pos _).le N hstep N le_rfl
    have hSm : Measurable (creditSum u ρ a N) :=
      Finset.measurable_sum _ fun j _ => (hYm j).mono (F.le _) le_rfl
    have hfi : Integrable (fun ω => Real.exp (-s * creditSum u ρ a N ω)) μ := by
      refine Integrable.of_mem_Icc 0 1 (measurable_const.mul hSm).exp.aemeasurable
        (ae_of_all _ fun ω => ⟨(Real.exp_pos _).le, ?_⟩)
      rw [Real.exp_le_one_iff]
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) => (hY j ω).1
      have h' : 0 ≤ creditSum u ρ a N ω := this
      nlinarith
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos _).le) hfi
      (Real.exp (-s * τ))
    have hsub : {ω | creditSum u ρ a N ω < τ} ⊆
        {ω | Real.exp (-s * τ) ≤ Real.exp (-s * creditSum u ρ a N ω)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact Real.exp_le_exp.2 (by nlinarith)
    have h1 : Real.exp (-s * τ) * μ.real {ω | creditSum u ρ a N ω < τ} ≤ K ^ N :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        (hmk.trans hint)
    have h2 : μ.real {ω | creditSum u ρ a N ω < τ} ≤ K ^ N / Real.exp (-s * τ) := by
      rw [le_div_iff₀ (Real.exp_pos _)]; linarith
    refine h2.trans (le_of_eq ?_)
    rw [hKdef, ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    rw [hsdef]
    field_simp
    ring
  · intro hA hB hτ
    have hall : ∀ j < N, ∀ᵐ ω ∂μ, a j ω = true := by
      intro j hj
      have hp : ∀ᵐ ω ∂μ, 1 ≤ condProb μ (G j) {ω | a j ω = true} ω := by
        filter_upwards [hHC j hj] with ω h
        have : δ (ρ j ω) = 0 := by cases ρ j ω <;> assumption
        simpa [this] using h
      have hI : ∫ ω, condProb μ (G j) {ω | a j ω = true} ω ∂μ =
          μ.real {ω | a j ω = true} := by
        rw [condProb, integral_condExp (hGm j), integral_indicator (F.le _ _ (hAm j))]
        simp
      have hge : (1 : ℝ) ≤ ∫ ω, condProb μ (G j) {ω | a j ω = true} ω ∂μ := by
        have := integral_mono_ae (integrable_const (1 : ℝ)) integrable_condExp hp
        simpa [condProb] using this
      have h1 : μ.real {ω | a j ω = true} = 1 :=
        le_antisymm measureReal_le_one (hI ▸ hge)
      have hc : μ {ω | a j ω = true}ᶜ = 0 := by
        rw [prob_compl_eq_zero_iff (F.le _ _ (hAm j))]
        rw [measureReal_def] at h1
        exact (ENNReal.toReal_eq_one_iff _).1 h1
      exact measure_eq_zero_iff_ae_notMem.1 hc |>.mono fun ω h => by simpa using h
    have hall' : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range N, a j ω = true :=
      (Finset.range N).eventually_all.2 fun j hj => hall j (Finset.mem_range.1 hj)
    filter_upwards [hall'] with ω h
    unfold creditSum
    calc τ ≤ N * min (u Arm.A) (u Arm.B) := hτ
      _ = ∑ j ∈ Finset.range N, min (u Arm.A) (u Arm.B) := by simp
      _ ≤ ∑ j ∈ Finset.range N, stepCredit u ρ a j ω := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [stepCredit, h j hj, if_true]
          cases ρ j ω
          · exact min_le_left _ _
          · exact min_le_right _ _
