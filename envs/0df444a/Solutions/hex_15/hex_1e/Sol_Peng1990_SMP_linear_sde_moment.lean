-- Prove2me | solution 1 for Peng1990.SMP.linear_sde_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:25:43.367534+00:00
-- url     : https://prove2.me/submissions/8f7d97af-cf21-4cd5-909b-66dcaac3bd1e

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_5b.hex_2a.Thm_Peng1990_SMP_ito_add_B
import Theorems.hex_65.hex_75.Thm_Peng1990_SMP_ito_exists
import Theorems.hex_78.hex_fd.Thm_Peng1990_SMP_ito_moment
import Theorems.hex_50.hex_0b.Thm_Peng1990_SMP_ito_moment_memLp
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP.SDE

section Aux
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem prog_sm_min {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
    {z : ℝ≥0 → Ω → E} (hz : IsStronglyProgressive 𝓕 z) (T : ℝ≥0) :
    StronglyMeasurable (fun q : ℝ × Ω => z (min q.1.toNNReal T) q.2) := by
  have h := hz T
  have hφ : Measurable[_, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun q : ℝ × Ω => ((⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), q.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact h.comp_measurable hφ

theorem prog_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝓕 : Filtration ℝ≥0 mΩ} {h : ℝ≥0 → Ω → E} (hh : IsStronglyProgressive 𝓕 h) :
    IsStronglyProgressive 𝓕 (fun t ω => ∫ s in Set.Icc (0 : ℝ) t, h s.toNNReal ω) := by
  intro i
  let mα : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
  have hF : StronglyMeasurable (fun q : (Set.Iic i × Ω) × ℝ =>
      ({r : (Set.Iic i × Ω) × ℝ | 0 ≤ r.2 ∧ r.2 ≤ (r.1.1 : ℝ)}).indicator
        (fun r => h (min r.2.toNNReal i) r.1.2) q) := by
    refine StronglyMeasurable.indicator ?_ ?_
    · have hφ : Measurable (fun r : (Set.Iic i × Ω) × ℝ =>
          ((⟨min r.2.toNNReal i, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic i), r.1.2)) := by
        refine Measurable.prodMk ?_ ?_
        · exact ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk
        · exact measurable_snd.comp measurable_fst
      exact (hh i).comp_measurable hφ
    · refine (measurableSet_le measurable_const measurable_snd).inter ?_
      exact measurableSet_le measurable_snd
        ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).coe_nnreal_real)
  have := hF.integral_prod_right' (ν := (volume : Measure ℝ))
  convert this using 1
  funext p
  show ∫ s in Set.Icc (0:ℝ) (p.1 : ℝ≥0), h s.toNNReal p.2 = _
  rw [← integral_indicator measurableSet_Icc]
  congr 1
  funext s
  simp only [Set.indicator, Set.mem_setOf_eq, Set.mem_Icc]
  split_ifs with hs
  · congr 1
    have : s.toNNReal ≤ i := by
      have h1 : s.toNNReal ≤ (p.1 : ℝ≥0) := by
        rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
      exact h1.trans p.1.2
    exact (min_eq_left this).symm
  · rfl

end Aux

theorem minkowski_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {ν : Measure β} [IsFiniteMeasure ν]
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) {p : ℝ} (hp : 1 < p) :
    (∫⁻ ω, (∫⁻ s, F s ω ∂μ) ^ p ∂ν) ^ (1 / p) ≤ ∫⁻ s, (∫⁻ ω, F s ω ^ p ∂ν) ^ (1 / p) ∂μ := by
  set G : β → ℝ≥0∞ := fun ω => ∫⁻ s, F s ω ∂μ with hGdef
  have hG : Measurable G := hF.lintegral_prod_left'
  set R := ∫⁻ s, (∫⁻ ω, F s ω ^ p ∂ν) ^ (1 / p) ∂μ
  have hp0 : 0 < p := by linarith
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < q := hpq.symm.pos
  have hpq' : 1 / p + 1 / q = 1 := by
    have := hpq.inv_add_inv_eq_one; simpa [one_div] using this
  have hpm1q : (p - 1) * q = p := by
    have h1 : q = p / (p - 1) := rfl
    have : p - 1 ≠ 0 := by linarith
    rw [h1]; field_simp

  have key : ∀ N : ℕ, ∫⁻ ω, (min (G ω) N) ^ p ∂ν ≤ R ^ p := by
    intro N
    set GN : β → ℝ≥0∞ := fun ω => min (G ω) N
    have hGN : Measurable GN := hG.min measurable_const
    have hGN_top : ∀ ω, GN ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top (ENNReal.natCast_ne_top N)
      (min_le_right _ _)
    set A := ∫⁻ ω, GN ω ^ p ∂ν
    have hA_top : A ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _ω, (N : ℝ≥0∞) ^ p ∂ν) ?_ ?_
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top N))
          (measure_ne_top ν _)
      · exact lintegral_mono fun ω => ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
    have h1 : A ≤ ∫⁻ ω, GN ω ^ (p - 1) * G ω ∂ν := by
      refine lintegral_mono fun ω => ?_
      by_cases h0 : GN ω = 0
      · simp [h0, ENNReal.zero_rpow_of_pos hp0]
      · calc GN ω ^ p = GN ω ^ (p - 1) * GN ω ^ (1 : ℝ) := by
              rw [← ENNReal.rpow_add _ _ h0 (hGN_top ω)]; ring_nf
          _ ≤ GN ω ^ (p - 1) * G ω := by
              rw [ENNReal.rpow_one]; exact mul_le_mul_right (min_le_left _ _) _
    have h2 : ∫⁻ ω, GN ω ^ (p - 1) * G ω ∂ν
        = ∫⁻ s, ∫⁻ ω, GN ω ^ (p - 1) * F s ω ∂ν ∂μ := by
      have : ∀ ω, GN ω ^ (p - 1) * G ω = ∫⁻ s, GN ω ^ (p - 1) * F s ω ∂μ := by
        intro ω
        have hm : Measurable fun s => F s ω :=
          hF.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_const_mul _ hm]
      simp_rw [this]
      refine lintegral_lintegral_swap ?_
      refine Measurable.aemeasurable ?_
      refine Measurable.mul ?_ ?_
      · exact (hGN.comp measurable_fst).pow_const _
      · exact hF.comp measurable_swap
    have h3 : ∀ s, ∫⁻ ω, GN ω ^ (p - 1) * F s ω ∂ν
        ≤ A ^ (1 / q) * (∫⁻ ω, F s ω ^ p ∂ν) ^ (1 / p) := by
      intro s
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm
        ((hGN.pow_const (p - 1)).aemeasurable)
        (g := fun ω => F s ω)
        ((hF.comp ((measurable_const (a := s)).prodMk measurable_id)).aemeasurable)
      refine hH.trans (le_of_eq ?_)
      congr 2
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.rpow_mul, hpm1q]
    have h4 : A ≤ A ^ (1 / q) * R := by
      calc A ≤ _ := h1
        _ = _ := h2
        _ ≤ ∫⁻ s, A ^ (1 / q) * (∫⁻ ω, F s ω ^ p ∂ν) ^ (1 / p) ∂μ := lintegral_mono h3
        _ = A ^ (1 / q) * R := lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA_top)
    by_cases hA0 : A = 0
    · rw [hA0]; positivity
    have hsplit : A = A ^ (1 / p) * A ^ (1 / q) := by
      rw [← ENNReal.rpow_add _ _ hA0 hA_top, hpq', ENNReal.rpow_one]
    have hAq0 : A ^ (1 / q) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hA0, hA_top]
    have hAqtop : A ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hA_top
    have h5 : A ^ (1 / p) ≤ R := by
      have : A ^ (1 / p) * A ^ (1 / q) ≤ R * A ^ (1 / q) := by
        rw [← hsplit, mul_comm R]; exact h4
      exact (ENNReal.mul_le_mul_iff_left hAq0 hAqtop).1 this
    calc A = (A ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul]; field_simp; rw [ENNReal.rpow_one]
      _ ≤ R ^ p := ENNReal.rpow_le_rpow h5 hp0.le

  have hlim : ∀ ω, Tendsto (fun N : ℕ => (min (G ω) N) ^ p) atTop (𝓝 (G ω ^ p)) := by
    intro ω
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    by_cases hG' : G ω = ⊤
    · simp only [hG', min_top_left] 
      exact ENNReal.tendsto_nat_nhds_top
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈(G ω).toReal⌉₊) fun N hN => ?_
      refine min_eq_left ?_
      calc G ω = ENNReal.ofReal (G ω).toReal := (ENNReal.ofReal_toReal hG').symm
        _ ≤ ENNReal.ofReal (N : ℝ) := ENNReal.ofReal_le_ofReal
            ((Nat.le_ceil _).trans (by exact_mod_cast hN))
        _ = N := ENNReal.ofReal_natCast N
  have hfat : ∫⁻ ω, G ω ^ p ∂ν ≤ R ^ p := by
    calc ∫⁻ ω, G ω ^ p ∂ν = ∫⁻ ω, liminf (fun N : ℕ => (min (G ω) N) ^ p) atTop ∂ν := by
          refine lintegral_congr fun ω => (hlim ω).liminf_eq.symm
      _ ≤ liminf (fun N : ℕ => ∫⁻ ω, (min (G ω) N) ^ p ∂ν) atTop :=
          lintegral_liminf_le fun N => (hG.min measurable_const).pow_const _
      _ ≤ R ^ p := liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨N, hN⟩ := hb.exists
          exact hN.trans (key N)
  calc (∫⁻ ω, G ω ^ p ∂ν) ^ (1 / p) ≤ (R ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hfat (by positivity)
      _ = R := by rw [← ENNReal.rpow_mul]; field_simp; rw [ENNReal.rpow_one]

theorem lint_Icc_ofReal_pow (c : ℝ) (hc : 0 ≤ c) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Set.Icc (0 : ℝ) t, ENNReal.ofReal (c * s ^ n)
      = ENNReal.ofReal (c * t ^ (n + 1) / (n + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero]
    ring_nf
  · exact (by fun_prop : Continuous fun s : ℝ => c * s ^ n).integrableOn_Icc
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun s hs => mul_nonneg hc (pow_nonneg hs.1 n)

theorem lint_Icc_ofReal_exp {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal κ * ∫⁻ s in Set.Icc (0 : ℝ) t, ENNReal.ofReal (Real.exp (κ * s))
      = ENNReal.ofReal (Real.exp (κ * t) - 1) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, ← ENNReal.ofReal_mul hκ.le]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hκ.ne', integral_exp]
    simp only [mul_zero, Real.exp_zero, smul_eq_mul]
    field_simp
  · exact (by fun_prop : Continuous fun s : ℝ => Real.exp (κ * s)).integrableOn_Icc
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun s _ => (Real.exp_pos _).le

theorem gronwall_enn {T : ℝ} {f : ℝ → ℝ≥0∞} {A K M : ℝ≥0∞} (hK : K ≠ ⊤) (hM : M ≠ ⊤)
    (hfM : ∀ t ∈ Set.Icc 0 T, f t ≤ M)
    (hf : ∀ t ∈ Set.Icc 0 T, f t ≤ A + K * ∫⁻ s in Set.Icc 0 t, f s) :
    ∀ t ∈ Set.Icc 0 T, f t ≤ A * ENNReal.ofReal (Real.exp (K.toReal * T)) := by
  set κ := K.toReal
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg

  have claim : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      f t ≤ A * ENNReal.ofReal (Real.exp (κ * t)) + M * ENNReal.ofReal (κ ^ n * t ^ n / n.factorial) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one, mul_one]
      exact (hfM t ht).trans le_add_self
    | succ n ih =>
      intro t ht
      have hmono : ∫⁻ s in Set.Icc 0 t, f s ≤ ∫⁻ s in Set.Icc 0 t,
          (A * ENNReal.ofReal (Real.exp (κ * s)) + M * ENNReal.ofReal (κ ^ n * s ^ n / n.factorial)) := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩
      refine (hf t ht).trans ?_
      by_cases hK0 : K = 0
      · simp only [hK0, zero_mul, add_zero]
        refine le_add_right ?_
        calc A = A * 1 := (mul_one A).symm
          _ ≤ _ := by
            gcongr
            rw [ENNReal.one_le_ofReal]; exact Real.one_le_exp (by
              simp [κ, hK0])
      have hκ : 0 < κ := ENNReal.toReal_pos hK0 hK
      have hKe : K = ENNReal.ofReal κ := (ENNReal.ofReal_toReal hK).symm
      refine (add_le_add le_rfl (mul_le_mul_right hmono K)).trans (le_of_eq ?_)
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
        lintegral_const_mul _ (by fun_prop)]
      have e1 := lint_Icc_ofReal_exp hκ ht.1
      have e2 := lint_Icc_ofReal_pow (κ ^ n / n.factorial) (by positivity) n ht.1
      simp_rw [show ∀ s : ℝ, κ ^ n * s ^ n / n.factorial = κ ^ n / n.factorial * s ^ n from
        fun s => by ring] at *
      rw [e2, mul_add, ← mul_assoc, mul_comm K A, mul_assoc, hKe, e1, ← mul_assoc,
        mul_comm (ENNReal.ofReal κ) M, mul_assoc, ← ENNReal.ofReal_mul hκ.le, ← add_assoc]
      congr 1
      · have : ENNReal.ofReal (Real.exp (κ * t)) = 1 + ENNReal.ofReal (Real.exp (κ * t) - 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
            (by linarith [Real.add_one_le_exp (κ * t), mul_nonneg hκ.le ht.1])]
          ring_nf
        rw [this, mul_add, mul_one]
      · congr 1
        rw [Nat.factorial_succ]; push_cast
        field_simp
        ring_nf
  intro t ht
  have hlim : Tendsto (fun n : ℕ => A * ENNReal.ofReal (Real.exp (κ * t))
      + M * ENNReal.ofReal (κ ^ n * t ^ n / n.factorial)) atTop
      (𝓝 (A * ENNReal.ofReal (Real.exp (κ * t)) + M * ENNReal.ofReal 0)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr hM))
    refine ENNReal.tendsto_ofReal ?_
    have := FloorSemiring.tendsto_pow_div_factorial_atTop (κ * t)
    simpa [mul_pow] using this
  rw [ENNReal.ofReal_zero, mul_zero, add_zero] at hlim
  refine (ge_of_tendsto' hlim fun n => claim n t ht).trans ?_
  gcongr
  exact ht.2

section Prog
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem prog_limUnder {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [Nonempty E]
    {𝓕 : Filtration ℝ≥0 mΩ} {x : ℕ → ℝ≥0 → Ω → E} (hx : ∀ m, IsStronglyProgressive 𝓕 (x m)) :
    IsStronglyProgressive 𝓕 (fun t ω => limUnder atTop (fun m => x m t ω)) := by
  intro i
  let mα : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
  exact StronglyMeasurable.limUnder (f := fun m (p : Set.Iic i × Ω) => x m p.1 p.2)
    (fun m => hx m i)

theorem lip_comp_prog {ι : Type*} [Fintype ι] {𝓕 : Filtration ℝ≥0 mΩ}
    {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
    (hb : ∀ x, IsStronglyProgressive 𝓕 (fun s ω => b s ω x))
    (hl : ∀ s ω x x', ‖b s ω x - b s ω x'‖ ≤ L * ‖x - x'‖)
    {x : ℝ≥0 → Ω → ι → ℝ} (hx : IsStronglyProgressive 𝓕 x) :
    IsStronglyProgressive 𝓕 (fun s ω => b s ω (x s ω)) := by
  intro i
  let mα : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
  have hcont : ∀ p : Set.Iic i × Ω, Continuous fun y : ι → ℝ => b p.1 p.2 y := by
    intro p
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun y y' => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact (hl _ _ y y').trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))
  have hu : StronglyMeasurable (Function.uncurry
      (fun (y : ι → ℝ) (p : Set.Iic i × Ω) => b p.1 p.2 y)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont (fun y => hb y i)
  have hφ : Measurable (fun p : Set.Iic i × Ω => (x p.1 p.2, p)) :=
    (hx i).measurable.prodMk measurable_id
  exact hu.comp_measurable hφ

end Prog

section Mom
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem aemeas_time_lint {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {H : ℝ≥0 → Ω → E} [SFinite P] (hH : IsStronglyProgressive 𝓕 H) {t T : ℝ≥0} (ht : t ≤ T) (q : ℝ) :
    AEMeasurable (fun s : ℝ => ∫⁻ ω, ‖H s.toNNReal ω‖ₑ ^ q ∂P)
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hm : Measurable (fun s : ℝ => ∫⁻ ω, ‖H (min s.toNNReal T) ω‖ₑ ^ q ∂P) :=
    ((prog_sm_min hH T).enorm.pow_const q).lintegral_prod_right'
  refine hm.aemeasurable.congr ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_
  have : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
  simp only [min_eq_left this]

theorem aemeas_time_eLp {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {H : ℝ≥0 → Ω → E} [SFinite P] (hH : IsStronglyProgressive 𝓕 H) {t T : ℝ≥0} (ht : t ≤ T) (q : ℝ) :
    AEMeasurable (fun s : ℝ => eLpNorm' (H s.toNNReal) q P)
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  unfold eLpNorm'
  exact (aemeas_time_lint hH ht q).pow_const _

theorem lint_pow_eq (k : ℕ) (f : Ω → ℝ) :
    ∫⁻ ω, ‖f ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P = ∫⁻ ω, ENNReal.ofReal (|f ω| ^ (2 * k)) ∂P := by
  refine lintegral_congr fun ω => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _)]

theorem int_pow_eq (k : ℕ) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    ∫ ω, |f ω| ^ (2 * k) ∂P = (∫⁻ ω, ‖f ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P).toReal := by
  rw [lint_pow_eq, integral_eq_lintegral_of_nonneg_ae]
  · exact Eventually.of_forall fun ω => by positivity
  · exact (hf.norm.pow (2 * k)).congr (Eventually.of_forall fun ω => by simp [Real.norm_eq_abs])

theorem sq_eLp {E : Type*} [NormedAddCommGroup E] (k : ℕ) (hk : 1 ≤ k) (f : Ω → E) :
    eLpNorm' f ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)
      = (∫⁻ ω, ‖f ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P) ^ (1 / (k : ℝ)) := by
  unfold eLpNorm'
  rw [← ENNReal.rpow_mul]
  congr 1
  have : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                           linarith
  push_cast; field_simp

end Mom

section Ito
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

theorem momC_pos (k : ℕ) : 0 < momC k := by unfold momC; positivity

theorem ito_moment_enn (hB : IsStdBrownian P B) {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (k : ℕ) (hk : 1 ≤ k) (hH : LmF (brownianFiltration hB) P T (2 * k) H) {t : ℝ≥0}
    (ht : t ≤ T) :
    eLpNorm' (J t) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) ≤ ENNReal.ofReal (momC k) *
      ∫⁻ s in Set.Icc (0 : ℝ) t, eLpNorm' (H s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) := by
  have hHp := hH.1
  set φ : ℝ → ℝ≥0∞ := fun s => eLpNorm' (H s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) with hφdef
  by_cases hφ : ∫⁻ s in Set.Icc (0 : ℝ) t, φ s = ⊤
  · rw [hφ, ENNReal.mul_top (by simp [momC_pos k])]; exact le_top
  have hφm : AEMeasurable φ (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    (aemeas_time_eLp hHp ht ((2 * k : ℕ) : ℝ)).pow_const _
  have hmom := ito_moment hB hJ k hk hH ht
  have hmem := ito_moment_memLp hB hJ k hk hH ht
  have hJfin : ∫⁻ ω, ‖J t ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P ≠ ⊤ := by
    have h1 := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num; omega) (ENNReal.natCast_ne_top _)] at h1
    have h2 : (2 * k : ℕ) ≠ 0 := by omega
    simp only [ENNReal.toReal_natCast] at h1
    have h3 : (0 : ℝ) < 1 / ((2 * k : ℕ) : ℝ) := by positivity
    exact (ENNReal.rpow_lt_top_iff_of_pos h3).1 h1 |>.ne
  rw [int_pow_eq k hmem.1] at hmom
  have hinner : ∀ s : ℝ, (∫ ω, |H s.toNNReal ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) = (φ s).toReal := by
    intro s
    have hm : AEStronglyMeasurable (H s.toNNReal) P :=
      ((hHp.stronglyAdapted s.toNNReal).mono ((brownianFiltration hB).le _)).aestronglyMeasurable
    rw [int_pow_eq k hm, hφdef]; dsimp only; rw [sq_eLp k hk, ENNReal.toReal_rpow]
  simp_rw [hinner] at hmom
  rw [integral_toReal hφm (ae_lt_top' hφm hφ)] at hmom
  rw [sq_eLp k hk, ← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hJfin),
    ← ENNReal.ofReal_toReal hφ, ← ENNReal.ofReal_mul (momC_pos k).le, ← ENNReal.toReal_rpow]
  exact ENNReal.ofReal_le_ofReal hmom

end Ito

section Gen
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem prog_pi {ι : Type*} [Fintype ι] {𝓕 : Filtration ℝ≥0 mΩ} {z : ℝ≥0 → Ω → ι → ℝ}
    (h : ∀ i, IsStronglyProgressive 𝓕 (fun s ω => z s ω i)) : IsStronglyProgressive 𝓕 z := by
  intro t
  let mα : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
  have : Measurable[mα] (fun p : Set.Iic t × Ω => z p.1 p.2) :=
    measurable_pi_iff.2 fun i => (h i t).measurable
  exact this.stronglyMeasurable

theorem prog_apply {ι : Type*} [Fintype ι] {𝓕 : Filtration ℝ≥0 mΩ} {z : ℝ≥0 → Ω → ι → ℝ}
    (hz : IsStronglyProgressive 𝓕 z) (i : ι) : IsStronglyProgressive 𝓕 (fun s ω => z s ω i) :=
  fun t => (continuous_apply i).comp_stronglyMeasurable (hz t)

theorem rpow_le_one_add (x : ℝ≥0∞) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : x ^ r ≤ 1 + x := by
  rcases le_or_gt x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx h0).trans le_self_add
  · calc x ^ r ≤ x ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hx.le h1
      _ = x := ENNReal.rpow_one x
      _ ≤ 1 + x := le_add_self

theorem pow_le_one_add_pow (a : ℝ≥0∞) {m n : ℕ} (h : m ≤ n) : a ^ m ≤ 1 + a ^ n := by
  rcases le_or_gt a 1 with ha | ha
  · exact (pow_le_one₀ bot_le ha).trans le_self_add
  · exact (pow_le_pow_right₀ ha.le h).trans le_add_self

theorem eLp_le_mul {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Ω → E} {g : Ω → F} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ ω ∂P, ‖f ω‖ ≤ c * ‖g ω‖)
    {q : ℝ} (hq : 0 < q) : eLpNorm' f q P ≤ ENNReal.ofReal c * eLpNorm' g q P := by
  calc eLpNorm' f q P ≤ eLpNorm' (c • fun ω => ‖g ω‖) q P := by
        refine eLpNorm'_mono_ae hq.le (h.mono fun ω hω => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_norm, Real.norm_of_nonneg hc]
        exact hω
    _ ≤ ‖c‖ₑ * eLpNorm' (fun ω => ‖g ω‖) q P := eLpNorm'_const_smul_le hq
    _ = ENNReal.ofReal c * eLpNorm' g q P := by
        rw [eLpNorm'_norm, Real.enorm_of_nonneg hc]

theorem lint_cs {f : ℝ → ℝ≥0∞} {t : ℝ} (hf : AEMeasurable f (volume.restrict (Set.Icc (0 : ℝ) t))) :
    (∫⁻ s in Set.Icc (0 : ℝ) t, f s) ^ (2 : ℝ)
      ≤ volume (Set.Icc (0 : ℝ) t) * ∫⁻ s in Set.Icc (0 : ℝ) t, f s ^ (2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Icc (0 : ℝ) t))
    Real.HolderConjugate.two_two hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, Set.univ_inter, one_mul] at h
  calc (∫⁻ s in Set.Icc (0 : ℝ) t, f s) ^ (2 : ℝ)
      ≤ ((∫⁻ s in Set.Icc (0 : ℝ) t, f s ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          * volume (Set.Icc (0 : ℝ) t) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num; rw [mul_comm]

theorem sq_add3 (a b c : ℝ≥0∞) : (a + b + c) ^ (2 : ℝ) ≤ 3 * (a ^ (2 : ℝ) + b ^ (2 : ℝ) + c ^ (2 : ℝ)) := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := (Finset.univ : Finset (Fin 3)))
    (f := ![a, b, c]) (p := 2) (by norm_num)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Finset.card_univ, Fintype.card_fin] at h
  norm_num at h ⊢
  exact h

theorem sq_sum {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) :
    (∑ x ∈ s, f x) ^ (2 : ℝ) ≤ (s.card : ℝ≥0∞) * ∑ x ∈ s, f x ^ (2 : ℝ) := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := s) (f := f) (p := 2) (by norm_num)
  norm_num at h ⊢
  exact h

theorem sq_sum2 {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ≥0∞) :
    (∑ x, ∑ y, f x y) ^ (2 : ℝ)
      ≤ ((Fintype.card α * Fintype.card β : ℕ) : ℝ≥0∞) * ∑ x, ∑ y, f x y ^ (2 : ℝ) := by
  calc (∑ x, ∑ y, f x y) ^ (2 : ℝ) ≤ (Fintype.card α : ℝ≥0∞) * ∑ x, (∑ y, f x y) ^ (2 : ℝ) :=
        sq_sum _ _
    _ ≤ (Fintype.card α : ℝ≥0∞) * ∑ x, ((Fintype.card β : ℝ≥0∞) * ∑ y, f x y ^ (2 : ℝ)) := by
        gcongr with x; exact sq_sum _ _
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]; push_cast; rfl

end Gen

section GenEst
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}

theorem gen_est (hB : IsStdBrownian P B) {ι : Type*} [Fintype ι] {Y Y0 : Ω → ι → ℝ}
    {h : ℝ≥0 → Ω → ι → ℝ} {G J : ι → Fin d → ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (ht : t ≤ T)
    (k : ℕ) (hk : 1 ≤ k) (hY0 : AEStronglyMeasurable Y0 P)
    (hh : IsStronglyProgressive (brownianFiltration hB) h)
    (hJ : ∀ i j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (G i j) (J i j))
    (hG : ∀ i j, LmF (brownianFiltration hB) P T (2 * k) (G i j))
    (hY : ∀ᵐ ω ∂P, ∀ i, Y ω i = Y0 ω i + (∫ s in Set.Icc (0 : ℝ) t, h s.toNNReal ω) i
      + ∑ j, J i j t ω) :
    eLpNorm' Y ((2 * k : ℕ) : ℝ) P ≤ eLpNorm' Y0 ((2 * k : ℕ) : ℝ) P
      + (∫⁻ s in Set.Icc (0 : ℝ) t, eLpNorm' (h s.toNNReal) ((2 * k : ℕ) : ℝ) P)
      + ∑ i, ∑ j, (ENNReal.ofReal (momC k) * ∫⁻ s in Set.Icc (0 : ℝ) t,
          eLpNorm' (G i j s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hp1 : (1 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  have hp0 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith
  let I : Ω → ι → ℝ := fun ω => ∫ s in Set.Icc (0 : ℝ) t, h s.toNNReal ω
  let S : Ω → ι → ℝ := fun ω i => ∑ j, J i j t ω
  have hYe : Y =ᵐ[P] Y0 + I + S := hY.mono fun ω hω => funext fun i => by
    simp only [Pi.add_apply, I, S]; exact hω i
  have hIm : AEStronglyMeasurable I P :=
    (((prog_integral hh).stronglyAdapted t).mono ((brownianFiltration hB).le t)).aestronglyMeasurable
  have hJm : ∀ i j, StronglyMeasurable (J i j t) := fun i j =>
    ((hJ i j).2.1 t).mono ((brownianFiltration hB).le t)
  have hSm : AEStronglyMeasurable S P :=
    (measurable_pi_lambda _ fun i => Finset.measurable_sum _ fun j _ =>
      (hJm i j).measurable).aestronglyMeasurable
  rw [eLpNorm'_congr_ae hYe]
  refine (eLpNorm'_add_le (hY0.add hIm) hSm hp1.le).trans ?_
  refine add_le_add ((eLpNorm'_add_le hY0 hIm hp1.le).trans (add_le_add le_rfl ?_)) ?_
  · 
    have hF : Measurable (Function.uncurry fun (s : ℝ) ω => ‖h (min s.toNNReal T) ω‖ₑ) :=
      (prog_sm_min hh T).enorm
    have hmk := minkowski_lintegral (μ := volume.restrict (Set.Icc (0 : ℝ) t)) (ν := P) hF hp1
    have hmin : ∀ s ∈ Set.Icc (0 : ℝ) t, min s.toNNReal T = s.toNNReal := fun s hs =>
      min_eq_left ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht)
    rw [eLpNorm'_eq_lintegral_enorm]
    refine le_trans ?_ (hmk.trans (le_of_eq ?_))
    · refine ENNReal.rpow_le_rpow (lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ hp0.le)
        (by positivity)
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      exact setLIntegral_congr_fun measurableSet_Icc fun s hs => by simp only [hmin s hs]
    · refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp only [hmin s hs, eLpNorm'_eq_lintegral_enorm]
  · 
    have hS1 : eLpNorm' S ((2 * k : ℕ) : ℝ) P ≤
        eLpNorm' (∑ i, ∑ j, fun ω => ‖J i j t ω‖) ((2 * k : ℕ) : ℝ) P := by
      refine eLpNorm'_mono_ae hp0.le (Eventually.of_forall fun ω => ?_)
      have hnn : 0 ≤ ∑ i, ∑ j, ‖J i j t ω‖ := by positivity
      simp only [Finset.sum_apply]
      rw [Real.norm_of_nonneg hnn]
      refine (pi_norm_le_iff_of_nonneg hnn).2 fun i => ?_
      refine (norm_sum_le _ _).trans ?_
      exact Finset.single_le_sum (f := fun i => ∑ j, ‖J i j t ω‖)
        (fun i _ => by positivity) (Finset.mem_univ i)
    refine hS1.trans ((eLpNorm'_sum_le (fun i _ => ?_) hp1.le).trans
      (Finset.sum_le_sum fun i _ => ?_))
    · exact Finset.aestronglyMeasurable_sum _ fun j _ => (hJm i j).aestronglyMeasurable.norm
    refine (eLpNorm'_sum_le (fun j _ => (hJm i j).aestronglyMeasurable.norm) hp1.le).trans
      (Finset.sum_le_sum fun j _ => ?_)
    rw [eLpNorm'_norm]
    have hm := ito_moment_enn hB (hJ i j) k hk (hG i j) ht
    calc eLpNorm' (J i j t) ((2 * k : ℕ) : ℝ) P
        = (eLpNorm' (J i j t) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow hm (by norm_num)

end GenEst

section Glue
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

theorem min_eq_of_mem {s : ℝ} {t T : ℝ≥0} (ht : t ≤ T) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    min s.toNNReal T = s.toNNReal :=
  min_eq_left ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht)

theorem toNNReal_le_of_mem {s : ℝ} {t : ℝ≥0} (hs : s ∈ Set.Icc (0 : ℝ) t) : s.toNNReal ≤ t :=
  Real.toNNReal_le_iff_le_coe.2 hs.2

theorem lint_swap {E : Type*} [NormedAddCommGroup E] {z : ℝ≥0 → Ω → E}
    (hz : IsStronglyProgressive 𝓕 z) (m : ℕ) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ₑ ^ m ∂volume ∂P
      = ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖z s.toNNReal ω‖ₑ ^ m ∂P := by
  have hF : Measurable (fun q : ℝ × Ω => ‖z (min q.1.toNNReal T) q.2‖ₑ ^ m) :=
    (prog_sm_min hz T).enorm.pow_const m
  calc ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ₑ ^ m ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖z (min s.toNNReal T) ω‖ₑ ^ m ∂volume ∂P := by
        refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp only [min_eq_of_mem le_rfl hs]
    _ = ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖z (min s.toNNReal T) ω‖ₑ ^ m ∂P :=
        lintegral_lintegral_swap ((hF.comp measurable_swap).aemeasurable)
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp only [min_eq_of_mem le_rfl hs]

theorem aemeas_time_lint_nat {E : Type*} [NormedAddCommGroup E]
    {H : ℝ≥0 → Ω → E} (hH : IsStronglyProgressive 𝓕 H) {t : ℝ≥0} (ht : t ≤ T) (m : ℕ) :
    AEMeasurable (fun s : ℝ => ∫⁻ ω, ‖H s.toNNReal ω‖ₑ ^ m ∂P)
      (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  have hm : Measurable (fun s : ℝ => ∫⁻ ω, ‖H (min s.toNNReal T) ω‖ₑ ^ m ∂P) :=
    ((prog_sm_min hH T).enorm.pow_const m).lintegral_prod_right'
  refine hm.aemeasurable.congr ?_
  refine (ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_
  simp only [min_eq_of_mem ht hs]

theorem allLmF_of_allMom {E : Type*} [NormedAddCommGroup E] {z : ℝ≥0 → Ω → E}
    (hz : IsStronglyProgressive 𝓕 z) (hm : AllMom P T z) : AllLmF 𝓕 P T z := by
  intro m
  refine ⟨hz, ?_⟩
  rw [lint_swap hz m]
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖z s.toNNReal ω‖ₑ ^ m ∂P
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, (⨆ t ≤ T, ∫⁻ ω, ‖z t ω‖ₑ ^ m ∂P) :=
        setLIntegral_mono' measurableSet_Icc fun s hs =>
          le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖z t ω‖ₑ ^ m ∂P) s.toNNReal
            (toNNReal_le_of_mem hs)
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top (hm m) ENNReal.ofReal_lt_top

theorem add_pow_le' (a b : ℝ≥0∞) (m : ℕ) : (a + b) ^ m ≤ 2 ^ m * a ^ m + 2 ^ m * b ^ m := by
  rw [← mul_add]
  rcases le_total a b with h | h
  · calc (a + b) ^ m ≤ (2 * b) ^ m := by gcongr; rw [two_mul]; exact add_le_add h le_rfl
      _ = 2 ^ m * b ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (a ^ m + b ^ m) := by gcongr; exact le_add_self
  · calc (a + b) ^ m ≤ (2 * a) ^ m := by gcongr; rw [two_mul]; exact add_le_add le_rfl h
      _ = 2 ^ m * a ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (a ^ m + b ^ m) := by gcongr; exact le_self_add

theorem lmF_of_bound {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {z : ℝ≥0 → Ω → E} {w : ℝ≥0 → Ω → F} {v : ℝ≥0 → Ω → G} {m : ℕ}
    {α β : ℝ≥0∞} (hα : α ≠ ⊤) (hβ : β ≠ ⊤) (hz : IsStronglyProgressive 𝓕 z)
    (hw : LmF 𝓕 P T m w) (hv : LmF 𝓕 P T m v)
    (h : ∀ s ω, ‖z s ω‖ₑ ^ m ≤ α * ‖w s ω‖ₑ ^ m + β * ‖v s ω‖ₑ ^ m) : LmF 𝓕 P T m z := by
  refine ⟨hz, ?_⟩
  have hw2 := hw.2; have hv2 := hv.2
  rw [lint_swap hz m]
  rw [lint_swap hw.1 m] at hw2
  rw [lint_swap hv.1 m] at hv2
  have hwm : ∀ s : ℝ, Measurable fun ω => ‖w s.toNNReal ω‖ₑ ^ m := fun s =>
    (((hw.1.stronglyAdapted s.toNNReal).mono (𝓕.le _)).enorm).pow_const m
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖z s.toNNReal ω‖ₑ ^ m ∂P
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, (α * ∫⁻ ω, ‖w s.toNNReal ω‖ₑ ^ m ∂P
          + β * ∫⁻ ω, ‖v s.toNNReal ω‖ₑ ^ m ∂P) := by
        refine lintegral_mono fun s => ?_
        rw [← lintegral_const_mul _ (hwm s), ← lintegral_const_mul' _ _ hβ,
          ← lintegral_add_left ((hwm s).const_mul α)]
        exact lintegral_mono fun ω => h _ _
    _ = α * (∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖w s.toNNReal ω‖ₑ ^ m ∂P)
          + β * (∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖v s.toNNReal ω‖ₑ ^ m ∂P) := by
        rw [lintegral_add_left' ((aemeas_time_lint_nat hw.1 le_rfl m).const_mul α),
          lintegral_const_mul'' _ (aemeas_time_lint_nat hw.1 le_rfl m),
          lintegral_const_mul'' _ (aemeas_time_lint_nat hv.1 le_rfl m)]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hα.lt_top hw2,
        ENNReal.mul_lt_top hβ.lt_top hv2⟩

theorem lmF_apply {ι : Type*} [Fintype ι] {z : ℝ≥0 → Ω → ι → ℝ} {m : ℕ} (hz : LmF 𝓕 P T m z)
    (i : ι) : LmF 𝓕 P T m (fun s ω => z s ω i) := by
  refine ⟨prog_apply hz.1 i, lt_of_le_of_lt ?_ hz.2⟩
  refine lintegral_mono fun ω => lintegral_mono fun s => ?_
  gcongr
  exact ENNReal.coe_le_coe.2 (nnnorm_le_pi_nnnorm _ i)

theorem lmF_coeff {ι : Type*} [Fintype ι] {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
    (hb : LipCoeff 𝓕 P T b L) {x : ℝ≥0 → Ω → ι → ℝ} (hx : IsStronglyProgressive 𝓕 x)
    (m : ℕ) (hxm : LmF 𝓕 P T m x) : LmF 𝓕 P T m (fun s ω => b s ω (x s ω)) := by
  refine lmF_of_bound (α := 2 ^ m) (β := 2 ^ m * ‖L‖ₑ ^ m) (by simp)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (ENNReal.pow_ne_top enorm_ne_top))
    (lip_comp_prog hb.prog hb.lip hx) (hb.zero m) hxm fun s ω => ?_
  have h1 : ‖b s ω (x s ω)‖ ≤ ‖b s ω 0‖ + |L| * ‖x s ω‖ := by
    have := hb.lip s ω (x s ω) 0
    rw [sub_zero] at this
    calc ‖b s ω (x s ω)‖ ≤ ‖b s ω 0‖ + ‖b s ω (x s ω) - b s ω 0‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖b s ω 0‖ + |L| * ‖x s ω‖ := by
          gcongr; exact this.trans (by gcongr; exact le_abs_self L)
  have h2 : ‖b s ω (x s ω)‖ₑ ≤ ‖b s ω 0‖ₑ + ‖L‖ₑ * ‖x s ω‖ₑ := by
    rw [← ofReal_norm_eq_enorm (b s ω (x s ω)), ← ofReal_norm_eq_enorm (b s ω 0),
      ← ofReal_norm_eq_enorm (x s ω), Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg L),
      ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  calc ‖b s ω (x s ω)‖ₑ ^ m ≤ (‖b s ω 0‖ₑ + ‖L‖ₑ * ‖x s ω‖ₑ) ^ m := by gcongr
    _ ≤ 2 ^ m * ‖b s ω 0‖ₑ ^ m + 2 ^ m * (‖L‖ₑ * ‖x s ω‖ₑ) ^ m := add_pow_le' _ _ _
    _ = _ := by rw [mul_pow, mul_assoc]

theorem lint_eLp_lt_top {E : Type*} [NormedAddCommGroup E] {z : ℝ≥0 → Ω → E} (k : ℕ)
    (hk : 1 ≤ k) (hz : LmF 𝓕 P T (2 * k) z) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ ((2 * k : ℕ) : ℝ)) :
    ∫⁻ s in Set.Icc (0 : ℝ) T, eLpNorm' (z s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ r < ⊤ := by
  have hp0 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  have h2 := hz.2
  rw [lint_swap hz.1] at h2
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, eLpNorm' (z s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ r
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, (1 + ∫⁻ ω, ‖z s.toNNReal ω‖ₑ ^ (2 * k) ∂P) := by
        refine lintegral_mono fun s => ?_
        rw [eLpNorm'_eq_lintegral_enorm, ← ENNReal.rpow_mul]
        simp_rw [ENNReal.rpow_natCast]
        exact rpow_le_one_add _ (by positivity) (by rw [one_div_mul_eq_div]; exact (div_le_one hp0).2 hr)
    _ = volume (Set.Icc (0 : ℝ) T) + ∫⁻ s in Set.Icc (0 : ℝ) T,
          ∫⁻ ω, ‖z s.toNNReal ω‖ₑ ^ (2 * k) ∂P := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top, h2⟩

theorem momBdd_of_eLp {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → Ω → E} (k : ℕ)
    (hk : 1 ≤ k) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ t ≤ T, eLpNorm' (x t) ((2 * k : ℕ) : ℝ) P ≤ C) {m : ℕ} (hm : m ≤ 2 * k) :
    MomBdd P T m x := by
  have hp0 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  unfold MomBdd
  refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    ENNReal.rpow_lt_top_of_nonneg hp0.le hC⟩ : 1 + C ^ ((2 * k : ℕ) : ℝ) < ⊤)
  calc ∫⁻ ω, ‖x t ω‖ₑ ^ m ∂P ≤ ∫⁻ ω, (1 + ‖x t ω‖ₑ ^ (2 * k)) ∂P :=
        lintegral_mono fun ω => pow_le_one_add_pow _ hm
    _ = 1 + ∫⁻ ω, ‖x t ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
        simp_rw [ENNReal.rpow_natCast]
    _ ≤ 1 + C ^ ((2 * k : ℕ) : ℝ) := by
        rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hp0]
        gcongr
        exact h t ht

theorem allMom_of_eLp {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → Ω → E}
    (h : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ≤ T, eLpNorm' (x t) ((2 * k : ℕ) : ℝ) P ≤ C) :
    AllMom P T x := by
  intro m
  obtain ⟨C, hC, hb⟩ := h (m + 1) (by omega)
  exact momBdd_of_eLp (m + 1) (by omega) hC hb (by omega)

theorem eLp_bdd_of_momBdd {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → Ω → E} (k : ℕ)
    (hk : 1 ≤ k) (hx : MomBdd P T (2 * k) x) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ≤ T, eLpNorm' (x t) ((2 * k : ℕ) : ℝ) P ≤ C := by
  have hp0 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  refine ⟨(⨆ t ≤ T, ∫⁻ ω, ‖x t ω‖ₑ ^ (2 * k) ∂P) ^ (1 / ((2 * k : ℕ) : ℝ)),
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hx.ne, fun t ht => ?_⟩
  rw [eLpNorm'_eq_lintegral_enorm]
  gcongr
  simp_rw [ENNReal.rpow_natCast]
  exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖x t ω‖ₑ ^ (2 * k) ∂P) t ht

end Glue

section Diff
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {ι : Type*} [Fintype ι]

private theorem sde_itoAdd (hB : IsStdBrownian P B) {T j H H' J J'}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J') :
    IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (fun s ω => H s ω + H' s ω)
      (fun t ω => J t ω + J' t ω) := ito_add_B hB hJ hJ'

theorem ito_sub (hB : IsStdBrownian P B) {j : Fin d} {H H' J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J') :
    IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (fun s ω => H s ω - H' s ω)
      (fun t ω => J t ω - J' t ω) := by
  have h := sde_itoAdd hB hJ (ito_smul hJ' (-1))
  have e1 : (fun s ω => H s ω + -1 * H' s ω) = fun s ω => H s ω - H' s ω := by
    funext s ω; ring
  have e2 : (fun t ω => J t ω + -1 * J' t ω) = fun t ω => J t ω - J' t ω := by
    funext s ω; ring
  rw [e1, e2] at h
  exact h

theorem lmF_sub {𝓕 : Filtration ℝ≥0 mΩ} {E : Type*} [NormedAddCommGroup E] {z w : ℝ≥0 → Ω → E}
    {m : ℕ} (hz : LmF 𝓕 P T m z) (hw : LmF 𝓕 P T m w) :
    LmF 𝓕 P T m (fun s ω => z s ω - w s ω) := by
  refine lmF_of_bound (α := 2 ^ m) (β := 2 ^ m) (by simp) (by simp) (hz.1.sub hw.1) hz hw
    fun s ω => ?_
  calc ‖z s ω - w s ω‖ₑ ^ m ≤ (‖z s ω‖ₑ + ‖w s ω‖ₑ) ^ m := by gcongr; exact enorm_sub_le
    _ ≤ _ := add_pow_le' _ _ _

theorem ae_integrableOn {𝓕 : Filtration ℝ≥0 mΩ} {E : Type*} [NormedAddCommGroup E]
    {h : ℝ≥0 → Ω → E} (hh : LmF 𝓕 P T 2 h) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ => h s.toNNReal ω) (Set.Icc 0 (t : ℝ)) := by
  have hF : Measurable (fun q : ℝ × Ω => ‖h (min q.1.toNNReal T) q.2‖ₑ ^ 2) :=
    (prog_sm_min hh.1 T).enorm.pow_const 2
  have hmeas : Measurable (fun ω => ∫⁻ s in Set.Icc (0 : ℝ) T, ‖h s.toNNReal ω‖ₑ ^ 2) := by
    have := hF.lintegral_prod_left' (μ := volume.restrict (Set.Icc (0 : ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun s hs => by simp only [min_eq_of_mem le_rfl hs]
  filter_upwards [ae_lt_top hmeas hh.2.ne] with ω hω
  refine ⟨?_, ?_⟩
  · have hsm : StronglyMeasurable (fun s : ℝ => h (min s.toNNReal T) ω) :=
      (prog_sm_min hh.1 T).comp_measurable measurable_prodMk_right
    refine hsm.aestronglyMeasurable.congr ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_
    simp only [min_eq_of_mem ht hs]
  · unfold HasFiniteIntegral
    calc ∫⁻ s in Set.Icc (0 : ℝ) t, ‖h s.toNNReal ω‖ₑ
        ≤ ∫⁻ s in Set.Icc (0 : ℝ) t, (1 + ‖h s.toNNReal ω‖ₑ ^ 2) :=
          lintegral_mono fun s => by
            simpa using pow_le_one_add_pow ‖h s.toNNReal ω‖ₑ (m := 1) (n := 2) (by norm_num)
      _ = volume (Set.Icc (0 : ℝ) t) + ∫⁻ s in Set.Icc (0 : ℝ) t, ‖h s.toNNReal ω‖ₑ ^ 2 := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
      _ ≤ volume (Set.Icc (0 : ℝ) t) + ∫⁻ s in Set.Icc (0 : ℝ) T, ‖h s.toNNReal ω‖ₑ ^ 2 := by
          exact add_le_add le_rfl (lintegral_mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht)))
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top, hω⟩

noncomputable def Kd (ι : Type*) [Fintype ι] (d : ℕ) (T : ℝ≥0) (L : ℝ) (k : ℕ) : ℝ≥0∞ :=
  3 * (ENNReal.ofReal |L| ^ (2 : ℝ) * ENNReal.ofReal T
    + ((Fintype.card ι * d : ℕ) : ℝ≥0∞) * (((Fintype.card ι * d : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal (momC k) * ENNReal.ofReal |L| ^ (2 : ℝ))))

theorem Kd_ne_top (ι : Type*) [Fintype ι] (d : ℕ) (T : ℝ≥0) (L : ℝ) (k : ℕ) :
    Kd ι d T L k ≠ ⊤ := by
  unfold Kd
  have h1 : ENNReal.ofReal |L| ^ (2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
  exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h1 (by simp),
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (by simp) h1))⟩)

theorem diff_est (hB : IsStdBrownian P B)
    {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
    (hb : LipCoeff (brownianFiltration hB) P T b L)
    (hc : ∀ j, LipCoeff (brownianFiltration hB) P T (c j) L)
    {z z' : ℝ≥0 → Ω → ι → ℝ} (hz : IsStronglyProgressive (brownianFiltration hB) z)
    (hz' : IsStronglyProgressive (brownianFiltration hB) z')
    {Y : Ω → ι → ℝ} {D : ι → Fin d → ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (ht : t ≤ T) (k : ℕ) (hk : 1 ≤ k)
    (hD : ∀ i j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => c j s ω (z s ω) i - c j s ω (z' s ω) i) (D i j))
    (hG : ∀ i j, LmF (brownianFiltration hB) P T (2 * k)
      (fun s ω => c j s ω (z s ω) i - c j s ω (z' s ω) i))
    (hY : ∀ᵐ ω ∂P, ∀ i, Y ω i = (∫ s in Set.Icc (0 : ℝ) t,
      (b s.toNNReal ω (z s.toNNReal ω) - b s.toNNReal ω (z' s.toNNReal ω))) i + ∑ j, D i j t ω) :
    eLpNorm' Y ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) ≤ Kd ι d T L k *
      ∫⁻ s in Set.Icc (0 : ℝ) t,
        eLpNorm' (fun ω => z s.toNNReal ω - z' s.toNNReal ω) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) := by
  have hp0 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  set Dz : ℝ → ℝ≥0∞ := fun s =>
    eLpNorm' (fun ω => z s.toNNReal ω - z' s.toNNReal ω) ((2 * k : ℕ) : ℝ) P with hDz
  have hh : IsStronglyProgressive (brownianFiltration hB)
      (fun s ω => b s ω (z s ω) - b s ω (z' s ω)) :=
    (lip_comp_prog hb.prog hb.lip hz).sub (lip_comp_prog hb.prog hb.lip hz')
  have hg := gen_est hB (Y := Y) (Y0 := fun _ => 0) ht k hk aestronglyMeasurable_const hh hD hG
    (hY.mono fun ω hω i => by rw [hω i]; simp)
  have hzero : eLpNorm' (fun _ : Ω => (0 : ι → ℝ)) ((2 * k : ℕ) : ℝ) P = 0 :=
    eLpNorm'_zero hp0
  rw [hzero, zero_add] at hg

  have hbd : ∀ s : ℝ, eLpNorm' (fun ω => b s.toNNReal ω (z s.toNNReal ω)
      - b s.toNNReal ω (z' s.toNNReal ω)) ((2 * k : ℕ) : ℝ) P ≤ ENNReal.ofReal |L| * Dz s := by
    intro s
    refine eLp_le_mul (abs_nonneg L) (Eventually.of_forall fun ω => ?_) hp0
    exact (hb.lip _ _ _ _).trans (by gcongr; exact le_abs_self L)
  have hcd : ∀ i j (s : ℝ), eLpNorm' (fun ω => c j s.toNNReal ω (z s.toNNReal ω) i
      - c j s.toNNReal ω (z' s.toNNReal ω) i) ((2 * k : ℕ) : ℝ) P ≤ ENNReal.ofReal |L| * Dz s := by
    intro i j s
    refine eLp_le_mul (abs_nonneg L) (Eventually.of_forall fun ω => ?_) hp0
    calc ‖c j s.toNNReal ω (z s.toNNReal ω) i - c j s.toNNReal ω (z' s.toNNReal ω) i‖
        = ‖(c j s.toNNReal ω (z s.toNNReal ω) - c j s.toNNReal ω (z' s.toNNReal ω)) i‖ := rfl
      _ ≤ ‖c j s.toNNReal ω (z s.toNNReal ω) - c j s.toNNReal ω (z' s.toNNReal ω)‖ :=
          norm_le_pi_norm _ i
      _ ≤ L * ‖z s.toNNReal ω - z' s.toNNReal ω‖ := (hc j).lip _ _ _ _
      _ ≤ |L| * ‖z s.toNNReal ω - z' s.toNNReal ω‖ := by gcongr; exact le_abs_self L
  set X : ℝ≥0∞ := ENNReal.ofReal (momC k) * ENNReal.ofReal |L| ^ (2 : ℝ) *
    ∫⁻ s in Set.Icc (0 : ℝ) t, Dz s ^ (2 : ℝ) with hX
  have hterm : ∀ i j, ((ENNReal.ofReal (momC k) * ∫⁻ s in Set.Icc (0 : ℝ) t,
      eLpNorm' (fun ω => c j s.toNNReal ω (z s.toNNReal ω) i
        - c j s.toNNReal ω (z' s.toNNReal ω) i) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
        ^ (2 : ℝ) ≤ X := by
    intro i j
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [hX, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun s => ?_
    calc _ ≤ (ENNReal.ofReal |L| * Dz s) ^ (2 : ℝ) := ENNReal.rpow_le_rpow (hcd i j s) (by norm_num)
      _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have hdrift : (∫⁻ s in Set.Icc (0 : ℝ) t, eLpNorm' (fun ω => b s.toNNReal ω (z s.toNNReal ω)
      - b s.toNNReal ω (z' s.toNNReal ω)) ((2 * k : ℕ) : ℝ) P) ^ (2 : ℝ)
      ≤ ENNReal.ofReal |L| ^ (2 : ℝ) * ENNReal.ofReal T * ∫⁻ s in Set.Icc (0 : ℝ) t, Dz s ^ (2 : ℝ) := by
    have hDm : AEMeasurable Dz (volume.restrict (Set.Icc (0 : ℝ) t)) :=
      aemeas_time_eLp (hz.sub hz') ht _
    calc _ ≤ (ENNReal.ofReal |L| * ∫⁻ s in Set.Icc (0 : ℝ) t, Dz s) ^ (2 : ℝ) := by
          rw [← lintegral_const_mul'' _ hDm]
          exact ENNReal.rpow_le_rpow (lintegral_mono hbd) (by norm_num)
      _ = ENNReal.ofReal |L| ^ (2 : ℝ) * (∫⁻ s in Set.Icc (0 : ℝ) t, Dz s) ^ (2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ ≤ ENNReal.ofReal |L| ^ (2 : ℝ) * (volume (Set.Icc (0 : ℝ) t) *
            ∫⁻ s in Set.Icc (0 : ℝ) t, Dz s ^ (2 : ℝ)) := by gcongr; exact lint_cs hDm
      _ ≤ _ := by
          rw [mul_assoc]; gcongr
          rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast ht)
  calc eLpNorm' Y ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)
      ≤ (0 + (∫⁻ s in Set.Icc (0 : ℝ) t, eLpNorm' (fun ω => b s.toNNReal ω (z s.toNNReal ω)
          - b s.toNNReal ω (z' s.toNNReal ω)) ((2 * k : ℕ) : ℝ) P)
          + ∑ i, ∑ j, (ENNReal.ofReal (momC k) * ∫⁻ s in Set.Icc (0 : ℝ) t,
            eLpNorm' (fun ω => c j s.toNNReal ω (z s.toNNReal ω) i
              - c j s.toNNReal ω (z' s.toNNReal ω) i) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ))
              ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [zero_add]; exact ENNReal.rpow_le_rpow hg (by norm_num)
    _ ≤ 3 * ((0 : ℝ≥0∞) ^ (2 : ℝ) + _ + _) := sq_add3 _ _ _
    _ ≤ 3 * (0 + ENNReal.ofReal |L| ^ (2 : ℝ) * ENNReal.ofReal T *
          (∫⁻ s in Set.Icc (0 : ℝ) t, Dz s ^ (2 : ℝ))
          + ((Fintype.card ι * d : ℕ) : ℝ≥0∞) * ∑ i : ι, ∑ j : Fin d, X) := by
        rw [ENNReal.zero_rpow_of_pos (by norm_num)]
        gcongr
        refine (sq_sum2 _).trans ?_
        simp only [Fintype.card_fin]
        gcongr with i _ j _
        exact hterm i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add, hX,
          Kd, hDz]
        push_cast
        ring

end Diff

section Picard
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {ι : Type*} [Fintype ι]

noncomputable def Jz (hB : IsStdBrownian P B) (T : ℝ≥0)
    (c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)) (z : ℝ≥0 → Ω → ι → ℝ) (i : ι) (j : Fin d) :
    ℝ≥0 → Ω → ℝ :=
  open Classical in
  if h : L2F (brownianFiltration hB) P T (fun s ω => c j s ω (z s ω) i) then
    (ito_exists hB j h).choose else fun _ _ => 0

noncomputable def Phi (hB : IsStdBrownian P B) (T : ℝ≥0) (ξ : ι → ℝ)
    (b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)) (c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ))
    (z : ℝ≥0 → Ω → ι → ℝ) : ℝ≥0 → Ω → ι → ℝ :=
  fun t ω => ξ + (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal ω (z s.toNNReal ω))
    + fun i => ∑ j, Jz hB T c z i j t ω

def Good (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (z : ℝ≥0 → Ω → ι → ℝ) : Prop :=
  IsStronglyProgressive 𝓕 z ∧ AllMom P T z

variable (hB : IsStdBrownian P B) (ξ : ι → ℝ)
  {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
  (hb : LipCoeff (brownianFiltration hB) P T b L)
  (hc : ∀ j, LipCoeff (brownianFiltration hB) P T (c j) L)
include hb hc

omit hb in
theorem Jz_spec {z : ℝ≥0 → Ω → ι → ℝ} (hz : Good (brownianFiltration hB) P T z) (i : ι)
    (j : Fin d) :
    IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j)
      (fun s ω => c j s ω (z s ω) i) (Jz hB T c z i j) ∧
    IsStronglyProgressive (brownianFiltration hB) (Jz hB T c z i j) := by
  have hL : L2F (brownianFiltration hB) P T (fun s ω => c j s ω (z s ω) i) :=
    lmF_apply (lmF_coeff (hc j) hz.1 2 (allLmF_of_allMom hz.1 hz.2 2)) i
  unfold Jz
  rw [dif_pos hL]
  exact (ito_exists hB j hL).choose_spec

omit hb in
theorem good_lmF_c {z : ℝ≥0 → Ω → ι → ℝ} (hz : Good (brownianFiltration hB) P T z) (m : ℕ)
    (i : ι) (j : Fin d) :
    LmF (brownianFiltration hB) P T m (fun s ω => c j s ω (z s ω) i) :=
  lmF_apply (lmF_coeff (hc j) hz.1 m (allLmF_of_allMom hz.1 hz.2 m)) i

theorem Phi_prog {z : ℝ≥0 → Ω → ι → ℝ} (hz : Good (brownianFiltration hB) P T z) :
    IsStronglyProgressive (brownianFiltration hB) (Phi hB T ξ b c z) := by
  have h1 := prog_integral (lip_comp_prog hb.prog hb.lip hz.1)
  have h2 : IsStronglyProgressive (brownianFiltration hB)
      (fun t ω => fun i => ∑ j, Jz hB T c z i j t ω) :=
    prog_pi fun i => IsStronglyProgressive.finsetSum (U := fun j => Jz hB T c z i j)
      fun j _ => (Jz_spec hB hc hz i j).2
  exact ((isStronglyProgressive_const _ ξ).add h1).add h2

theorem Phi_eq {z : ℝ≥0 → Ω → ι → ℝ} (hz : Good (brownianFiltration hB) P T z) {t : ℝ≥0}
    (ht : t ≤ T) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ => b s.toNNReal ω (z s.toNNReal ω)) (Set.Icc 0 (t : ℝ)) ∧
      ∀ i, Phi hB T ξ b c z t ω i = ξ i
        + (∫ s in Set.Icc (0 : ℝ) t, b s.toNNReal ω (z s.toNNReal ω)) i
        + ∑ j, Jz hB T c z i j t ω :=
  (ae_integrableOn (lmF_coeff hb hz.1 2 (allLmF_of_allMom hz.1 hz.2 2)) ht).mono
    fun ω h => ⟨h, fun i => rfl⟩

theorem Phi_good {z : ℝ≥0 → Ω → ι → ℝ} (hz : Good (brownianFiltration hB) P T z) :
    Good (brownianFiltration hB) P T (Phi hB T ξ b c z) := by
  refine ⟨Phi_prog hB ξ hb hc hz, allMom_of_eLp fun k hk => ?_⟩
  have hp0 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  have h1k : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  have h2k : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  have hbL := lmF_coeff hb hz.1 (2 * k) (allLmF_of_allMom hz.1 hz.2 (2 * k))
  refine ⟨eLpNorm' (fun _ : Ω => ξ) ((2 * k : ℕ) : ℝ) P
    + (∫⁻ s in Set.Icc (0 : ℝ) T, eLpNorm' (fun ω => b s.toNNReal ω (z s.toNNReal ω))
        ((2 * k : ℕ) : ℝ) P)
    + ∑ i, ∑ j, (ENNReal.ofReal (momC k) * ∫⁻ s in Set.Icc (0 : ℝ) T,
        eLpNorm' (fun ω => c j s.toNNReal ω (z s.toNNReal ω) i) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ))
          ^ (1 / 2 : ℝ), ?_, fun t ht => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩
    · rw [eLpNorm'_const _ hp0, measure_univ, ENNReal.one_rpow, mul_one]; exact enorm_ne_top
    · have := lint_eLp_lt_top k hk hbL (r := 1) zero_le_one h1k
      simp only [ENNReal.rpow_one] at this
      exact this.ne
    · refine ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ => ?_
      refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
      exact (lint_eLp_lt_top k hk (good_lmF_c hB hc hz (2 * k) i j) (r := 2) (by norm_num)
        h2k).ne
  · have hg := gen_est hB (Y := Phi hB T ξ b c z t) (Y0 := fun _ => ξ)
      (h := fun s ω => b s ω (z s ω)) (G := fun i j s ω => c j s ω (z s ω) i)
      (J := Jz hB T c z) ht k hk aestronglyMeasurable_const (lip_comp_prog hb.prog hb.lip hz.1)
      (fun i j => (Jz_spec hB hc hz i j).1) (fun i j => good_lmF_c hB hc hz (2 * k) i j)
      (Eventually.of_forall fun ω i => rfl)
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht)
    refine hg.trans (add_le_add (add_le_add le_rfl (lintegral_mono_set hsub))
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        ENNReal.rpow_le_rpow (mul_le_mul_right (lintegral_mono_set hsub) _) (by norm_num)))

theorem Phi_diff {z z' : ℝ≥0 → Ω → ι → ℝ} (hz : Good (brownianFiltration hB) P T z)
    (hz' : Good (brownianFiltration hB) P T z') (k : ℕ) (hk : 1 ≤ k) {t : ℝ≥0} (ht : t ≤ T) :
    eLpNorm' (fun ω => Phi hB T ξ b c z t ω - Phi hB T ξ b c z' t ω) ((2 * k : ℕ) : ℝ) P
      ^ (2 : ℝ) ≤ Kd ι d T L k * ∫⁻ s in Set.Icc (0 : ℝ) t,
        eLpNorm' (fun ω => z s.toNNReal ω - z' s.toNNReal ω) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) := by
  refine diff_est hB hb hc hz.1 hz'.1 ht k hk
    (D := fun i j t ω => Jz hB T c z i j t ω - Jz hB T c z' i j t ω)
    (fun i j => ito_sub hB (Jz_spec hB hc hz i j).1 (Jz_spec hB hc hz' i j).1)
    (fun i j => lmF_sub (good_lmF_c hB hc hz (2 * k) i j) (good_lmF_c hB hc hz' (2 * k) i j)) ?_
  filter_upwards [Phi_eq hB ξ hb hc hz ht, Phi_eq hB ξ hb hc hz' ht] with ω h1 h2 i
  show Phi hB T ξ b c z t ω i - Phi hB T ξ b c z' t ω i = _
  rw [h1.2 i, h2.2 i, integral_sub h1.1 h2.1, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

end Picard

section Iter
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {ι : Type*} [Fintype ι]

theorem eLp_sub_le {E : Type*} [NormedAddCommGroup E] {f g : Ω → E}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm' (fun ω => f ω - g ω) q P ≤ eLpNorm' f q P + eLpNorm' g q P := by
  have : (fun ω => f ω - g ω) = f + -g := by funext ω; simp [sub_eq_add_neg]
  rw [this]
  exact (eLpNorm'_add_le hf hg.neg hq).trans (by rw [eLpNorm'_neg])

theorem eLp_sub_tri {E : Type*} [NormedAddCommGroup E] {f g h : Ω → E}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hh : AEStronglyMeasurable h P) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm' (fun ω => f ω - h ω) q P
      ≤ eLpNorm' (fun ω => f ω - g ω) q P + eLpNorm' (fun ω => g ω - h ω) q P := by
  have : (fun ω => f ω - h ω) = (fun ω => f ω - g ω) + (fun ω => g ω - h ω) := by
    funext ω; simp
  rw [this]
  exact eLpNorm'_add_le (hf.sub hg) (hg.sub hh) hq

theorem eLp_sub_comm {E : Type*} [NormedAddCommGroup E] (f g : Ω → E) (q : ℝ) :
    eLpNorm' (fun ω => f ω - g ω) q P = eLpNorm' (fun ω => g ω - f ω) q P := by
  have : (fun ω => f ω - g ω) = -(fun ω => g ω - f ω) := by funext ω; simp
  rw [this, eLpNorm'_neg]

theorem prog_aesm {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {z : ℝ≥0 → Ω → E} (hz : IsStronglyProgressive 𝓕 z) (t : ℝ≥0) :
    AEStronglyMeasurable (z t) P :=
  ((hz.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable

noncomputable def xs (hB : IsStdBrownian P B) (T : ℝ≥0) (ξ : ι → ℝ)
    (b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)) (c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)) :
    ℕ → ℝ≥0 → Ω → ι → ℝ
  | 0 => fun _ _ => ξ
  | m + 1 => Phi hB T ξ b c (xs hB T ξ b c m)

theorem good_const {𝓕 : Filtration ℝ≥0 mΩ} (ξ : ι → ℝ) : Good 𝓕 P T (fun _ _ => ξ) := by
  refine ⟨isStronglyProgressive_const _ ξ, fun m => ?_⟩
  unfold MomBdd
  refine lt_of_le_of_lt (iSup₂_le fun t _ => le_of_eq ?_) (ENNReal.pow_ne_top (n := m) (by simp : ‖ξ‖ₑ ≠ ⊤)).lt_top
  rw [lintegral_const, measure_univ, mul_one]

theorem real_sqrt_le {A x y : ℝ} (_hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : A ≤ x * y) :
    A ^ (1 / 2 : ℝ) ≤ x + y := by
  rw [← Real.sqrt_eq_rpow]
  calc Real.sqrt A ≤ Real.sqrt ((x + y) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = x + y := Real.sqrt_sq (by positivity)

variable (hB : IsStdBrownian P B) (ξ : ι → ℝ)
  {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
  (hb : LipCoeff (brownianFiltration hB) P T b L)
  (hc : ∀ j, LipCoeff (brownianFiltration hB) P T (c j) L)
include hb hc

theorem xs_good : ∀ m, Good (brownianFiltration hB) P T (xs hB T ξ b c m)
  | 0 => good_const ξ
  | m + 1 => Phi_good hB ξ hb hc (xs_good m)

theorem xs_decay (k : ℕ) (hk : 1 ≤ k) {D : ℝ≥0∞} (hDt : D ≠ ⊤) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : Kd ι d T L k = ENNReal.ofReal K)
    (hD : ∀ t ≤ T, eLpNorm' (fun ω => xs hB T ξ b c 1 t ω - xs hB T ξ b c 0 t ω)
      ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) ≤ D) :
    ∀ m, ∀ t ∈ Set.Icc (0 : ℝ) T,
      eLpNorm' (fun ω => xs hB T ξ b c (m + 1) t.toNNReal ω - xs hB T ξ b c m t.toNNReal ω)
        ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) ≤ D * ENNReal.ofReal (K ^ m / m.factorial * t ^ m) := by
  intro m
  induction m with
  | zero =>
    intro t ht
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one,
      mul_one]
    exact hD _ (Real.toNNReal_le_iff_le_coe.2 ht.2)
  | succ m ih =>
    intro t ht
    have ht' : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 ht.2
    have h1 := Phi_diff hB ξ hb hc (xs_good hB ξ hb hc (m + 1)) (xs_good hB ξ hb hc m) k hk ht'
    rw [Real.coe_toNNReal t ht.1, hK] at h1
    refine h1.trans ?_
    calc ENNReal.ofReal K * ∫⁻ s in Set.Icc (0 : ℝ) t, eLpNorm' (fun ω =>
          xs hB T ξ b c (m + 1) s.toNNReal ω - xs hB T ξ b c m s.toNNReal ω)
            ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)
        ≤ ENNReal.ofReal K * ∫⁻ s in Set.Icc (0 : ℝ) t,
            D * ENNReal.ofReal (K ^ m / m.factorial * s ^ m) :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun s hs =>
            ih s ⟨hs.1, hs.2.trans ht.2⟩) _
      _ = D * ENNReal.ofReal (K ^ (m + 1) / (m + 1).factorial * t ^ (m + 1)) := by
          rw [lintegral_const_mul' _ _ hDt, lint_Icc_ofReal_pow _ (by positivity) m ht.1,
            mul_left_comm, ← ENNReal.ofReal_mul hK0]
          congr 2
          rw [Nat.factorial_succ]; push_cast
          field_simp
          ring

theorem xs_summable (k : ℕ) (hk : 1 ≤ k) :
    ∃ E : ℕ → ℝ≥0∞, ∑' m, E m ≠ ⊤ ∧ ∀ m, ∀ t ≤ T,
      eLpNorm' (fun ω => xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω)
        ((2 * k : ℕ) : ℝ) P ≤ E m := by
  have h1k : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  obtain ⟨C1, hC1, hb1⟩ := eLp_bdd_of_momBdd k hk ((xs_good hB ξ hb hc 1).2 (2 * k))
  obtain ⟨C0, hC0, hb0⟩ := eLp_bdd_of_momBdd k hk ((xs_good hB ξ hb hc 0).2 (2 * k))
  set D := (C1 + C0) ^ (2 : ℝ) with hDdef
  have hDt : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.2 ⟨hC1, hC0⟩)
  have hD : ∀ t ≤ T, eLpNorm' (fun ω => xs hB T ξ b c 1 t ω - xs hB T ξ b c 0 t ω)
      ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) ≤ D := fun t ht =>
    ENNReal.rpow_le_rpow ((eLp_sub_le (prog_aesm (xs_good hB ξ hb hc 1).1 t)
      (prog_aesm (xs_good hB ξ hb hc 0).1 t) h1k).trans (add_le_add (hb1 t ht) (hb0 t ht)))
      (by norm_num)
  set K := (Kd ι d T L k).toReal with hKdef
  have hK : Kd ι d T L k = ENNReal.ofReal K := (ENNReal.ofReal_toReal (Kd_ne_top ι d T L k)).symm
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hdec := xs_decay hB ξ hb hc k hk hDt hK0 hK hD
  refine ⟨fun m => D ^ (1 / 2 : ℝ) * ENNReal.ofReal ((4 * K * T) ^ m / m.factorial + (1 / 4) ^ m),
    ?_, fun m t ht => ?_⟩
  · rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
      ((Real.summable_pow_div_factorial _).add (summable_geometric_of_lt_one (by norm_num)
        (by norm_num)))]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hDt) ENNReal.ofReal_ne_top
  · have h := hdec m t ⟨t.2, by exact_mod_cast ht⟩
    simp only [Real.toNNReal_coe] at h
    calc eLpNorm' (fun ω => xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω) ((2 * k : ℕ) : ℝ) P
        = (eLpNorm' (fun ω => xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω)
            ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ (D * ENNReal.ofReal (K ^ m / m.factorial * (t : ℝ) ^ m)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h (by norm_num)
      _ = D ^ (1 / 2 : ℝ) * ENNReal.ofReal ((K ^ m / m.factorial * (t : ℝ) ^ m) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      _ ≤ _ := by
          dsimp only
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          refine real_sqrt_le (by positivity) (by positivity) (by positivity) ?_
          have e : (4 * K * T) ^ m / m.factorial * (1 / 4 : ℝ) ^ m = (K * T) ^ m / m.factorial := by
            rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; ring
          rw [e, div_mul_eq_mul_div, ← mul_pow]
          gcongr

end Iter

section Limit
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {ι : Type*} [Fintype ι]

noncomputable def xlim (hB : IsStdBrownian P B) (T : ℝ≥0) (ξ : ι → ℝ)
    (b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)) (c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)) :
    ℝ≥0 → Ω → ι → ℝ :=
  fun t ω => limUnder atTop (fun m => xs hB T ξ b c m t ω)

variable (hB : IsStdBrownian P B) (ξ : ι → ℝ)
  {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
  (hb : LipCoeff (brownianFiltration hB) P T b L)
  (hc : ∀ j, LipCoeff (brownianFiltration hB) P T (c j) L)
include hb hc

theorem xs_tendsto {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, Tendsto (fun m => xs hB T ξ b c m t ω) atTop (𝓝 (xlim hB T ξ b c t ω)) := by
  obtain ⟨E, hE, hEb⟩ := xs_summable hB ξ hb hc 1 le_rfl
  have hΔm : ∀ m, AEStronglyMeasurable
      (fun ω => xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω) P := fun m =>
    (prog_aesm (xs_good hB ξ hb hc (m + 1)).1 t).sub (prog_aesm (xs_good hB ξ hb hc m).1 t)
  have hint : ∫⁻ ω, ∑' m, ‖xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω‖ₑ ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun m => (hΔm m).enorm]
    refine ne_top_of_le_ne_top hE (ENNReal.tsum_le_tsum fun m => ?_)
    calc ∫⁻ ω, ‖xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω‖ₑ ∂P
        = eLpNorm' (fun ω => xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω) 1 P := by
          simp [eLpNorm'_eq_lintegral_enorm]
      _ ≤ eLpNorm' (fun ω => xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω)
            ((2 * 1 : ℕ) : ℝ) P :=
          eLpNorm'_le_eLpNorm'_of_exponent_le one_pos (by norm_num) P (hΔm m)
      _ ≤ E m := hEb m t ht
  have hmeas : AEMeasurable
      (fun ω => ∑' m, ‖xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω‖ₑ) P :=
    AEMeasurable.ennreal_tsum fun m => (hΔm m).enorm
  filter_upwards [ae_lt_top' hmeas hint] with ω hω
  have hs : Summable fun m => xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω :=
    Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 hω.ne)
  obtain ⟨S, hS⟩ := hs
  have htend : Tendsto (fun m => xs hB T ξ b c m t ω) atTop (𝓝 (ξ + S)) := by
    refine ((hS.tendsto_sum_nat).const_add ξ).congr fun m => ?_
    rw [Finset.sum_range_sub (fun i => xs hB T ξ b c i t ω)]
    simp [xs]
  exact tendsto_nhds_limUnder ⟨_, htend⟩

theorem xs_partial (k : ℕ) (hk : 1 ≤ k) {E : ℕ → ℝ≥0∞}
    (hEb : ∀ m, ∀ t ≤ T, eLpNorm' (fun ω => xs hB T ξ b c (m + 1) t ω - xs hB T ξ b c m t ω)
      ((2 * k : ℕ) : ℝ) P ≤ E m) (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ n, eLpNorm' (fun ω => xs hB T ξ b c (m + n) t ω - xs hB T ξ b c m t ω) ((2 * k : ℕ) : ℝ) P
      ≤ ∑ l ∈ Finset.range n, E (l + m) := by
  have hp0 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  have h1k : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  intro n
  induction n with
  | zero =>
    have : (fun ω => xs hB T ξ b c (m + 0) t ω - xs hB T ξ b c m t ω) = 0 := by
      funext ω; simp
    rw [this, eLpNorm'_zero hp0]; exact bot_le
  | succ n ih =>
    calc eLpNorm' (fun ω => xs hB T ξ b c (m + (n + 1)) t ω - xs hB T ξ b c m t ω)
          ((2 * k : ℕ) : ℝ) P
        ≤ eLpNorm' (fun ω => xs hB T ξ b c (m + n + 1) t ω - xs hB T ξ b c (m + n) t ω)
            ((2 * k : ℕ) : ℝ) P
          + eLpNorm' (fun ω => xs hB T ξ b c (m + n) t ω - xs hB T ξ b c m t ω)
            ((2 * k : ℕ) : ℝ) P :=
          eLp_sub_tri (prog_aesm (xs_good hB ξ hb hc (m + n + 1)).1 t)
            (prog_aesm (xs_good hB ξ hb hc (m + n)).1 t) (prog_aesm (xs_good hB ξ hb hc m).1 t) h1k
      _ ≤ E (m + n) + ∑ l ∈ Finset.range n, E (l + m) := add_le_add (hEb (m + n) t ht) ih
      _ = ∑ l ∈ Finset.range (n + 1), E (l + m) := by
          rw [Finset.sum_range_succ, add_comm, add_comm n m]

theorem xlim_tail (k : ℕ) (hk : 1 ≤ k) :
    ∃ E : ℕ → ℝ≥0∞, ∑' m, E m ≠ ⊤ ∧ ∀ m, ∀ t ≤ T,
      eLpNorm' (fun ω => xlim hB T ξ b c t ω - xs hB T ξ b c m t ω) ((2 * k : ℕ) : ℝ) P
        ≤ ∑' l, E (l + m) := by
  have hp0 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  obtain ⟨E, hE, hEb⟩ := xs_summable hB ξ hb hc k hk
  refine ⟨E, hE, fun m t ht => ?_⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => xs hB T ξ b c (m + n) t ω - xs hB T ξ b c m t ω) atTop
      (𝓝 (xlim hB T ξ b c t ω - xs hB T ξ b c m t ω)) := by
    filter_upwards [xs_tendsto hB ξ hb hc ht] with ω h
    have h' := (tendsto_add_atTop_iff_nat m).2 h
    exact (h'.congr fun n => by rw [add_comm]).sub_const _
  refine (Lp.eLpNorm'_lim_le_liminf_eLpNorm' hp0 (fun n =>
    (prog_aesm (xs_good hB ξ hb hc (m + n)).1 t).sub (prog_aesm (xs_good hB ξ hb hc m).1 t))
    hlim).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun n => ?_))
  exact (xs_partial hB ξ hb hc k hk hEb m ht n).trans (ENNReal.sum_le_tsum _)

theorem xlim_good : Good (brownianFiltration hB) P T (xlim hB T ξ b c) := by
  have hprog : IsStronglyProgressive (brownianFiltration hB) (xlim hB T ξ b c) :=
    prog_limUnder fun m => (xs_good hB ξ hb hc m).1
  refine ⟨hprog, allMom_of_eLp fun k hk => ?_⟩
  have hp0 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  have h1k : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; linarith
  obtain ⟨E, hE, htail⟩ := xlim_tail hB ξ hb hc k hk
  refine ⟨eLpNorm' (fun _ : Ω => ξ) ((2 * k : ℕ) : ℝ) P + ∑' l, E (l + 0), ?_, fun t ht => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨?_, by simpa using hE⟩
    rw [eLpNorm'_const _ hp0, measure_univ, ENNReal.one_rpow, mul_one]; exact enorm_ne_top
  · have e : xlim hB T ξ b c t = xs hB T ξ b c 0 t
        + (fun ω => xlim hB T ξ b c t ω - xs hB T ξ b c 0 t ω) := by
      funext ω; simp
    rw [e]
    exact (eLpNorm'_add_le (prog_aesm (xs_good hB ξ hb hc 0).1 t)
      ((prog_aesm hprog t).sub (prog_aesm (xs_good hB ξ hb hc 0).1 t)) h1k).trans
      (add_le_add le_rfl (htail 0 t ht))

theorem xlim_eq {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω => xlim hB T ξ b c t ω - Phi hB T ξ b c (xlim hB T ξ b c) t ω) =ᵐ[P] 0 := by
  have xg := xlim_good hB ξ hb hc
  obtain ⟨E, hE, htail⟩ := xlim_tail hB ξ hb hc 1 le_rfl
  set τ : ℕ → ℝ≥0∞ := fun m => ∑' l, E (l + m) with hτdef
  have hτ : Tendsto τ atTop (𝓝 0) := ENNReal.tendsto_sum_nat_add E hE
  set C : ℝ≥0∞ := (Kd ι d T L 1 * ENNReal.ofReal T) ^ (1 / 2 : ℝ) with hC
  have hCt : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (Kd_ne_top ι d T L 1) ENNReal.ofReal_ne_top)
  have h1k : (1 : ℝ) ≤ ((2 * 1 : ℕ) : ℝ) := by norm_num
  have hbound : ∀ m, eLpNorm' (fun ω => xlim hB T ξ b c t ω
      - Phi hB T ξ b c (xlim hB T ξ b c) t ω) ((2 * 1 : ℕ) : ℝ) P ≤ τ (m + 1) + C * τ m := by
    intro m
    refine (eLp_sub_tri (g := xs hB T ξ b c (m + 1) t) (prog_aesm xg.1 t)
      (prog_aesm (xs_good hB ξ hb hc (m + 1)).1 t)
      (prog_aesm (Phi_prog hB ξ hb hc xg) t) h1k).trans (add_le_add (htail (m + 1) t ht) ?_)
    have hd := Phi_diff hB ξ hb hc (xs_good hB ξ hb hc m) xg 1 le_rfl ht
    have hint : ∫⁻ s in Set.Icc (0 : ℝ) t, eLpNorm' (fun ω => xs hB T ξ b c m s.toNNReal ω
        - xlim hB T ξ b c s.toNNReal ω) ((2 * 1 : ℕ) : ℝ) P ^ (2 : ℝ)
        ≤ ENNReal.ofReal T * τ m ^ (2 : ℝ) := by
      calc _ ≤ ∫⁻ s in Set.Icc (0 : ℝ) t, τ m ^ (2 : ℝ) := by
            refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
            refine ENNReal.rpow_le_rpow ?_ (by norm_num)
            rw [eLp_sub_comm]
            exact htail m _ ((toNNReal_le_of_mem hs).trans ht)
        _ = τ m ^ (2 : ℝ) * volume (Set.Icc (0 : ℝ) t) := setLIntegral_const _ _
        _ ≤ τ m ^ (2 : ℝ) * ENNReal.ofReal T := by
            gcongr
            rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast ht)
        _ = _ := mul_comm _ _
    calc eLpNorm' (fun ω => xs hB T ξ b c (m + 1) t ω - Phi hB T ξ b c (xlim hB T ξ b c) t ω)
          ((2 * 1 : ℕ) : ℝ) P
        = (eLpNorm' (fun ω => Phi hB T ξ b c (xs hB T ξ b c m) t ω
            - Phi hB T ξ b c (xlim hB T ξ b c) t ω) ((2 * 1 : ℕ) : ℝ) P ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num; rfl
      _ ≤ (Kd ι d T L 1 * (ENNReal.ofReal T * τ m ^ (2 : ℝ))) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (hd.trans (mul_le_mul_right hint _)) (by norm_num)
      _ = C * τ m := by
          rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  have hlim : Tendsto (fun m => τ (m + 1) + C * τ m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => τ (m + 1)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 hτ
    have h2 : Tendsto (fun m => C * τ m) atTop (𝓝 (C * 0)) := ENNReal.Tendsto.const_mul hτ (Or.inr hCt)
    simpa using h1.add h2
  have h0 := le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  exact (eLpNorm'_eq_zero_iff (by norm_num) ((prog_aesm xg.1 t).sub
    (prog_aesm (Phi_prog hB ξ hb hc xg) t))).1 h0

end Limit

end Peng1990.SMP.SDE

namespace Peng1990.SMP.SDE

section Lin
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0} {ι : Type*} [Fintype ι]

theorem norm_mulVec_le {M : Matrix ι ι ℝ} {L : ℝ} (h : ∀ i i', |M i i'| ≤ L) (w : ι → ℝ) :
    ‖M *ᵥ w‖ ≤ (Fintype.card ι * |L|) * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hw : ∀ i', |w i'| ≤ ‖w‖ := fun i' => by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i'
  calc ‖(M *ᵥ w) i‖ = |∑ i', M i i' * w i'| := by
        simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    _ ≤ ∑ i', |M i i' * w i'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i' : ι, |L| * ‖w‖ := Finset.sum_le_sum fun i' _ => by
        rw [abs_mul]
        exact mul_le_mul ((h i i').trans (le_abs_self L)) (hw i') (abs_nonneg _) (abs_nonneg _)
    _ = (Fintype.card ι * |L|) * ‖w‖ := by
        simp [Finset.sum_const, Finset.card_univ]; ring

theorem norm_lin_le {M : Matrix ι ι ℝ} {L : ℝ} (h : ∀ i i', |M i i'| ≤ L) (w v : ι → ℝ) :
    ‖M *ᵥ w + v‖ ≤ (Fintype.card ι * |L|) * ‖w‖ + ‖v‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_mulVec_le h w) le_rfl)

theorem lin_lipCoeff {𝓕 : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → Matrix ι ι ℝ} {a : ℝ≥0 → Ω → ι → ℝ}
    {L : ℝ} (hA : ∀ i i', IsStronglyProgressive 𝓕 (fun s ω => A s ω i i'))
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (ha : AllLmF 𝓕 P T a) :
    LipCoeff 𝓕 P T (fun s ω z => A s ω *ᵥ z + a s ω) (Fintype.card ι * |L|) where
  prog z := by
    refine prog_pi fun i => ?_
    have e : (fun s ω => (A s ω *ᵥ z + a s ω) i)
        = fun s ω => ∑ i', A s ω i i' * z i' + a s ω i := by
      funext s ω; simp [Matrix.mulVec, dotProduct]
    rw [e]
    exact (IsStronglyProgressive.finsetSum (U := fun i' s ω => A s ω i i' * z i')
      fun i' _ => (hA i i').mul (isStronglyProgressive_const _ _)).add (prog_apply (ha 0).1 i)
  lip s ω z z' := by
    rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    exact norm_mulVec_le (hAb s ω) _
  zero := by
    intro m
    convert ha m using 1
    funext s ω
    simp

theorem eLp_add_bound {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {Y : Ω → E} {f : Ω → F} {g : Ω → G}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ ω, ‖Y ω‖ ≤ α * ‖f ω‖ + ‖g ω‖) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm' Y q P ≤ ENNReal.ofReal α * eLpNorm' f q P + eLpNorm' g q P := by
  calc eLpNorm' Y q P ≤ eLpNorm' ((fun ω => α * ‖f ω‖) + (fun ω => ‖g ω‖)) q P :=
        eLpNorm'_mono_ae (by linarith) (Eventually.of_forall fun ω => by
          simp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (by positivity)]
          exact h ω)
    _ ≤ eLpNorm' (fun ω => α * ‖f ω‖) q P + eLpNorm' (fun ω => ‖g ω‖) q P :=
        eLpNorm'_add_le (hf.norm.const_mul α) hg.norm hq
    _ ≤ _ := add_le_add (eLp_le_mul hα (Eventually.of_forall fun ω =>
          le_of_eq (by rw [Real.norm_of_nonneg (by positivity)])) (by linarith))
          (le_of_eq eLpNorm'_norm)

theorem int_norm_pow_eq {E : Type*} [NormedAddCommGroup E] (k : ℕ) {f : Ω → E}
    (hf : AEStronglyMeasurable f P) :
    ∫ ω, ‖f ω‖ ^ (2 * k) ∂P = (∫⁻ ω, ‖f ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => ‖f ω‖ ^ (2 * k))
    (Eventually.of_forall fun ω => by positivity)
    ((continuous_pow (2 * k)).comp_aestronglyMeasurable hf.norm)]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.rpow_natCast, ← ofReal_norm_eq_enorm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem real_sq_eq {E : Type*} [NormedAddCommGroup E] (k : ℕ) (hk : 1 ≤ k) {f : Ω → E}
    (hf : AEStronglyMeasurable f P) :
    (∫ ω, ‖f ω‖ ^ (2 * k) ∂P) ^ (1 / (k : ℝ))
      = (eLpNorm' f ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)).toReal := by
  rw [int_norm_pow_eq k hf, sq_eLp k hk, ENNReal.toReal_rpow]

theorem real_root_eq {E : Type*} [NormedAddCommGroup E] (k : ℕ) {f : Ω → E}
    (hf : AEStronglyMeasurable f P) :
    (∫ ω, ‖f ω‖ ^ (2 * k) ∂P) ^ (1 / (2 * k : ℝ))
      = (eLpNorm' f ((2 * k : ℕ) : ℝ) P).toReal := by
  rw [int_norm_pow_eq k hf, eLpNorm'_eq_lintegral_enorm, ← ENNReal.toReal_rpow]
  push_cast; rfl

theorem sq_add2 (a b : ℝ≥0∞) : (a + b) ^ (2 : ℝ) ≤ 2 * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := (Finset.univ : Finset (Fin 2)))
    (f := ![a, b]) (p := 2) (by norm_num)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.card_univ, Fintype.card_fin] at h
  norm_num at h ⊢
  exact h

theorem mul_add_le_mul (a b c e : ℝ≥0∞) : a * b + c * e ≤ (a + c) * (b + e) := by
  calc a * b + c * e ≤ a * b + a * e + (c * b + c * e) := add_le_add le_self_add le_add_self
    _ = (a + c) * (b + e) := by ring

end Lin

end Peng1990.SMP.SDE

namespace Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {ι : Type*} [Fintype ι]

theorem lip_comp_progressive {𝓕 : Filtration ℝ≥0 mΩ} {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
    (hb : ∀ x, IsStronglyProgressive 𝓕 (fun s ω => b s ω x))
    (hl : ∀ s ω x x', ‖b s ω x - b s ω x'‖ ≤ L * ‖x - x'‖)
    {x : ℝ≥0 → Ω → ι → ℝ} (hx : IsStronglyProgressive 𝓕 x) :
    IsStronglyProgressive 𝓕 (fun s ω => b s ω (x s ω)) := by
  exact SDE.lip_comp_prog hb hl hx

theorem sde_exists (hB : IsStdBrownian P B) (ξ : ι → ℝ)
    {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
    (hb : LipCoeff (brownianFiltration hB) P T b L)
    (hc : ∀ j, LipCoeff (brownianFiltration hB) P T (c j) L) :
    ∃ x, SolvesSDE (brownianFiltration hB) P T B ξ b c x ∧ AllMom P T x := by
  have xg := SDE.xlim_good hB ξ hb hc
  refine ⟨SDE.xlim hB T ξ b c, ⟨xg.1, xg.2 2, SDE.Jz hB T c (SDE.xlim hB T ξ b c),
    fun i j => (SDE.Jz_spec hB hc xg i j).1, fun t ht => ?_⟩, xg.2⟩
  filter_upwards [SDE.xlim_eq hB ξ hb hc ht, SDE.Phi_eq hB ξ hb hc xg ht] with ω h1 h2
  refine ⟨h2.1, fun i => ?_⟩
  have h1' : SDE.xlim hB T ξ b c t ω = SDE.Phi hB T ξ b c (SDE.xlim hB T ξ b c) t ω :=
    sub_eq_zero.1 h1
  rw [h1']
  exact h2.2 i

theorem sde_unique (hB : IsStdBrownian P B) {ξ : ι → ℝ}
    {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
    (hb : LipCoeff (brownianFiltration hB) P T b L)
    (hc : ∀ j, LipCoeff (brownianFiltration hB) P T (c j) L)
    {x x' : ℝ≥0 → Ω → ι → ℝ}
    (hx : SolvesSDE (brownianFiltration hB) P T B ξ b c x)
    (hx' : SolvesSDE (brownianFiltration hB) P T B ξ b c x') :
    ∀ t ≤ T, x t =ᵐ[P] x' t := by
  obtain ⟨hxp, hxm, J, hJ, hxe⟩ := hx
  obtain ⟨hxp', hxm', J', hJ', hxe'⟩ := hx'
  have hL2 : ∀ i j, LmF (brownianFiltration hB) P T (2 * 1)
      (fun s ω => c j s ω (x s ω) i - c j s ω (x' s ω) i) := fun i j =>
    SDE.lmF_sub (hJ i j).1 (hJ' i j).1
  set f : ℝ → ℝ≥0∞ := fun t => eLpNorm' (fun ω => x t.toNNReal ω - x' t.toNNReal ω)
    ((2 * 1 : ℕ) : ℝ) P ^ (2 : ℝ) with hfdef
  have hrec : ∀ t ∈ Set.Icc (0 : ℝ) T, f t ≤ 0 + SDE.Kd ι d T L 1 * ∫⁻ s in Set.Icc 0 t, f s := by
    intro t ht
    have ht' : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 ht.2
    have h := SDE.diff_est hB hb hc hxp hxp' ht' 1 le_rfl
      (Y := fun ω => x t.toNNReal ω - x' t.toNNReal ω)
      (D := fun i j t ω => J i j t ω - J' i j t ω) (fun i j => SDE.ito_sub hB (hJ i j) (hJ' i j))
      hL2 (by
        filter_upwards [hxe t.toNNReal ht', hxe' t.toNNReal ht'] with ω h1 h2 i
        show x t.toNNReal ω i - x' t.toNNReal ω i = _
        rw [h1.2 i, h2.2 i, integral_sub h1.1 h2.1, Pi.sub_apply, Finset.sum_sub_distrib]
        ring)
    rw [Real.coe_toNNReal t ht.1] at h
    rw [zero_add]
    exact h
  obtain ⟨C, hC, hCb⟩ := SDE.eLp_bdd_of_momBdd 1 le_rfl (x := x) hxm
  obtain ⟨C', hC', hCb'⟩ := SDE.eLp_bdd_of_momBdd 1 le_rfl (x := x') hxm'
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) T, f t ≤ (C + C') ^ (2 : ℝ) := by
    intro t ht
    have ht' : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 ht.2
    refine ENNReal.rpow_le_rpow ((SDE.eLp_sub_le (SDE.prog_aesm hxp _) (SDE.prog_aesm hxp' _)
      (by norm_num)).trans (add_le_add (hCb _ ht') (hCb' _ ht'))) (by norm_num)
  have hg := SDE.gronwall_enn (SDE.Kd_ne_top ι d T L 1)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.2 ⟨hC, hC'⟩)) hM hrec
  intro t ht
  have h0 := hg t ⟨t.2, by exact_mod_cast ht⟩
  rw [zero_mul, nonpos_iff_eq_zero] at h0
  simp only [hfdef, Real.toNNReal_coe] at h0
  have h00 : eLpNorm' (fun ω => x t ω - x' t ω) ((2 * 1 : ℕ) : ℝ) P = 0 := by
    rcases ENNReal.rpow_eq_zero_iff.1 h0 with h | h
    · exact h.1
    · norm_num at h
  have := (eLpNorm'_eq_zero_iff (by norm_num)
    ((SDE.prog_aesm hxp t).sub (SDE.prog_aesm hxp' t))).1 h00
  exact this.mono fun ω hω => sub_eq_zero.1 hω

theorem sde_allMom (hB : IsStdBrownian P B) {ξ : ι → ℝ}
    {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
    (hb : LipCoeff (brownianFiltration hB) P T b L)
    (hc : ∀ j, LipCoeff (brownianFiltration hB) P T (c j) L)
    {x : ℝ≥0 → Ω → ι → ℝ} (hx : SolvesSDE (brownianFiltration hB) P T B ξ b c x) :
    AllMom P T x := by
  obtain ⟨y, hy, hym⟩ := sde_exists hB ξ hb hc
  have hu := sde_unique hB hb hc hx hy
  intro m
  unfold MomBdd
  have e : ∀ t, t ≤ T → ∫⁻ ω, ‖x t ω‖ₑ ^ m ∂P = ∫⁻ ω, ‖y t ω‖ₑ ^ m ∂P := fun t ht =>
    lintegral_congr_ae ((hu t ht).mono fun ω h => by simp only [h])
  calc (⨆ t ≤ T, ∫⁻ ω, ‖x t ω‖ₑ ^ m ∂P) = ⨆ t ≤ T, ∫⁻ ω, ‖y t ω‖ₑ ^ m ∂P :=
        iSup_congr fun t => iSup_congr fun ht => e t ht
    _ < ⊤ := hym m

theorem sde_coeff_allLmF (hB : IsStdBrownian P B) {ξ : ι → ℝ}
    {b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {c : Fin d → ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)} {L : ℝ}
    (hb : LipCoeff (brownianFiltration hB) P T b L)
    (hc : ∀ j, LipCoeff (brownianFiltration hB) P T (c j) L)
    {x : ℝ≥0 → Ω → ι → ℝ} (hx : SolvesSDE (brownianFiltration hB) P T B ξ b c x) :
    AllLmF (brownianFiltration hB) P T (fun s ω => b s ω (x s ω)) ∧
      ∀ j, AllLmF (brownianFiltration hB) P T (fun s ω => c j s ω (x s ω)) := by
  have hm := sde_allMom hB hb hc hx
  have hxl := SDE.allLmF_of_allMom hx.1 hm
  exact ⟨fun m => SDE.lmF_coeff hb hx.1 m (hxl m), fun j m => SDE.lmF_coeff (hc j) hx.1 m (hxl m)⟩

theorem linear_sde_moment (hB : IsStdBrownian P B) {L : ℝ}
    (A : ℝ≥0 → Ω → Matrix ι ι ℝ) (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ)
    (hA : ∀ i i', IsStronglyProgressive (brownianFiltration hB) (fun s ω => A s ω i i'))
    (hC : ∀ j i i', IsStronglyProgressive (brownianFiltration hB) (fun s ω => C j s ω i i'))
    (hAb : ∀ s ω i i', |A s ω i i'| ≤ L) (hCb : ∀ j s ω i i', |C j s ω i i'| ≤ L)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, ∀ (a : ℝ≥0 → Ω → ι → ℝ) (c : Fin d → ℝ≥0 → Ω → ι → ℝ) (x : ℝ≥0 → Ω → ι → ℝ),
      AllLmF (brownianFiltration hB) P T a → (∀ j, AllLmF (brownianFiltration hB) P T (c j)) →
      SolvesSDE (brownianFiltration hB) P T B 0 (fun s ω z => A s ω *ᵥ z + a s ω)
        (fun j s ω z => C j s ω *ᵥ z + c j s ω) x →
      ∀ t ≤ T, (∫ ω, ‖x t ω‖ ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤
        K * ((∫ s in Set.Icc (0 : ℝ) T,
                (∫ ω, ‖a s.toNNReal ω‖ ^ (2 * k) ∂P) ^ (1 / (2 * k : ℝ))) ^ 2
          + ∑ j, ∫ s in Set.Icc (0 : ℝ) T,
                (∫ ω, ‖c j s.toNNReal ω‖ ^ (2 * k) ∂P) ^ (1 / (k : ℝ))) := by
  classical
  set n : ℕ := Fintype.card ι with hn
  have hΛ0 : 0 ≤ (Fintype.card ι : ℝ) * |L| := by positivity
  set le : ℝ≥0∞ := ENNReal.ofReal ((Fintype.card ι : ℝ) * |L|) with hle
  set mc : ℝ≥0∞ := ENNReal.ofReal (momC k) with hmc
  set K1 : ℝ≥0∞ := 3 * (2 * le ^ (2 : ℝ) * ENNReal.ofReal T
    + ((n * d : ℕ) : ℝ≥0∞) * (((n * d : ℕ) : ℝ≥0∞) * (mc * (2 * le ^ (2 : ℝ))))) with hK1
  set K0 : ℝ≥0∞ := 3 * (2 + ((n * d : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * (mc * 2))) with hK0
  set Ex : ℝ≥0∞ := ENNReal.ofReal (Real.exp (K1.toReal * T)) with hEx
  have hle2 : le ^ (2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hK1t : K1 ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) hle2) ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) hle2)))⟩)
  refine ⟨(K0 * Ex).toReal, fun a c x ha hc hx t ht => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by push_cast; linarith
  have h1k : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by push_cast; linarith
  have h2k : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by push_cast; linarith
  have hbL := SDE.lin_lipCoeff (P := P) (T := T) hA hAb ha
  have hcL := fun j => SDE.lin_lipCoeff (P := P) (T := T) (hC j) (hCb j) (hc j)
  have hm := sde_allMom hB hbL hcL hx
  have hcoef := sde_coeff_allLmF hB hbL hcL hx
  obtain ⟨hxp, -, J, hJ, hxe⟩ := hx
  have hap := (ha 0).1
  have hcp := fun j => (hc j 0).1

  have hAfin : ∫⁻ s in Set.Icc (0 : ℝ) T, eLpNorm' (a s.toNNReal) ((2 * k : ℕ) : ℝ) P ≠ ⊤ := by
    have := SDE.lint_eLp_lt_top k hk (ha (2 * k)) (r := 1) zero_le_one h1k
    simp only [ENNReal.rpow_one] at this
    exact this.ne
  have hCfin : ∀ j, ∫⁻ s in Set.Icc (0 : ℝ) T,
      eLpNorm' (c j s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) ≠ ⊤ := fun j =>
    (SDE.lint_eLp_lt_top k hk (hc j (2 * k)) (r := 2) (by norm_num) h2k).ne
  set α : ℝ≥0∞ := (∫⁻ s in Set.Icc (0 : ℝ) T, eLpNorm' (a s.toNNReal) ((2 * k : ℕ) : ℝ) P)
    ^ (2 : ℝ) with hα
  set β : Fin d → ℝ≥0∞ := fun j => ∫⁻ s in Set.Icc (0 : ℝ) T,
      eLpNorm' (c j s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) with hβ
  have hαt : α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAfin
  set A0 : ℝ≥0∞ := 3 * (2 * α + ((n * d : ℕ) : ℝ≥0∞) * ∑ _i : ι, ∑ j, mc * (2 * β j)) with hA0

  have hrec : ∀ t' : ℝ≥0, t' ≤ T →
      eLpNorm' (x t') ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) ≤ A0 + K1 * ∫⁻ s in Set.Icc (0 : ℝ) t',
        eLpNorm' (x s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) := by
    intro t' ht'
    have hXm := SDE.aemeas_time_eLp (P := P) hxp ht' ((2 * k : ℕ) : ℝ)
    have hg := SDE.gen_est hB (Y := x t') (Y0 := fun _ => (0 : ι → ℝ))
      (h := fun s ω => A s ω *ᵥ x s ω + a s ω)
      (G := fun i j s ω => (C j s ω *ᵥ x s ω + c j s ω) i) (J := J) ht' k hk
      aestronglyMeasurable_const (SDE.lip_comp_prog hbL.prog hbL.lip hxp) hJ
      (fun i j => SDE.lmF_apply (hcoef.2 j (2 * k)) i) ((hxe t' ht').mono fun ω h => h.2)
    have hz0 : eLpNorm' (fun _ : Ω => (0 : ι → ℝ)) ((2 * k : ℕ) : ℝ) P = 0 := eLpNorm'_zero hp0
    rw [hz0, zero_add] at hg
    have hhb : ∀ s : ℝ, eLpNorm' (fun ω => A s.toNNReal ω *ᵥ x s.toNNReal ω + a s.toNNReal ω)
        ((2 * k : ℕ) : ℝ) P ≤ le * eLpNorm' (x s.toNNReal) ((2 * k : ℕ) : ℝ) P
          + eLpNorm' (a s.toNNReal) ((2 * k : ℕ) : ℝ) P := fun s =>
      SDE.eLp_add_bound (SDE.prog_aesm hxp _) (SDE.prog_aesm hap _) hΛ0 (fun ω =>
        SDE.norm_lin_le (hAb _ ω) _ _) h1k
    have hGb : ∀ i j (s : ℝ), eLpNorm' (fun ω => (C j s.toNNReal ω *ᵥ x s.toNNReal ω
        + c j s.toNNReal ω) i) ((2 * k : ℕ) : ℝ) P
        ≤ le * eLpNorm' (x s.toNNReal) ((2 * k : ℕ) : ℝ) P
          + eLpNorm' (c j s.toNNReal) ((2 * k : ℕ) : ℝ) P := fun i j s =>
      SDE.eLp_add_bound (SDE.prog_aesm hxp _) (SDE.prog_aesm (hcp j) _) hΛ0 (fun ω =>
        (norm_le_pi_norm _ i).trans (SDE.norm_lin_le (hCb j _ ω) _ _)) h1k
    set I2 := ∫⁻ s in Set.Icc (0 : ℝ) t', eLpNorm' (x s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)
      with hI2
    have hsub : Set.Icc (0 : ℝ) t' ⊆ Set.Icc 0 T :=
      Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht')
    have hI1 : (∫⁻ s in Set.Icc (0 : ℝ) t', eLpNorm' (fun ω => A s.toNNReal ω *ᵥ x s.toNNReal ω
        + a s.toNNReal ω) ((2 * k : ℕ) : ℝ) P) ^ (2 : ℝ)
        ≤ 2 * le ^ (2 : ℝ) * ENNReal.ofReal T * I2 + 2 * α := by
      calc _ ≤ (∫⁻ s in Set.Icc (0 : ℝ) t', (le * eLpNorm' (x s.toNNReal) ((2 * k : ℕ) : ℝ) P
              + eLpNorm' (a s.toNNReal) ((2 * k : ℕ) : ℝ) P)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow (lintegral_mono hhb) (by norm_num)
        _ = (le * (∫⁻ s in Set.Icc (0 : ℝ) t', eLpNorm' (x s.toNNReal) ((2 * k : ℕ) : ℝ) P)
              + ∫⁻ s in Set.Icc (0 : ℝ) t', eLpNorm' (a s.toNNReal) ((2 * k : ℕ) : ℝ) P)
              ^ (2 : ℝ) := by
            rw [lintegral_add_left' (hXm.const_mul le), lintegral_const_mul'' _ hXm]
        _ ≤ 2 * ((le * (∫⁻ s in Set.Icc (0 : ℝ) t', eLpNorm' (x s.toNNReal) ((2 * k : ℕ) : ℝ) P))
              ^ (2 : ℝ) + (∫⁻ s in Set.Icc (0 : ℝ) t',
                eLpNorm' (a s.toNNReal) ((2 * k : ℕ) : ℝ) P) ^ (2 : ℝ)) := SDE.sq_add2 _ _
        _ ≤ 2 * (le ^ (2 : ℝ) * (ENNReal.ofReal T * I2) + α) := by
            refine mul_le_mul_right (add_le_add ?_ ?_) _
            · rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
              refine mul_le_mul_right ((SDE.lint_cs hXm).trans (mul_le_mul_left ?_ _)) _
              rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast ht')
            · exact ENNReal.rpow_le_rpow (lintegral_mono_set hsub) (by norm_num)
        _ = 2 * le ^ (2 : ℝ) * ENNReal.ofReal T * I2 + 2 * α := by ring
    have hI3 : ∀ i j, ((mc * ∫⁻ s in Set.Icc (0 : ℝ) t', eLpNorm' (fun ω =>
        (C j s.toNNReal ω *ᵥ x s.toNNReal ω + c j s.toNNReal ω) i) ((2 * k : ℕ) : ℝ) P
          ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤ mc * (2 * le ^ (2 : ℝ) * I2 + 2 * β j) := by
      intro i j
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      refine mul_le_mul_right ?_ _
      have hCm := SDE.aemeas_time_eLp (P := P) (hcp j) ht' ((2 * k : ℕ) : ℝ)
      calc _ ≤ ∫⁻ s in Set.Icc (0 : ℝ) t', (2 * le ^ (2 : ℝ) *
              eLpNorm' (x s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)
              + 2 * eLpNorm' (c j s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)) := by
            refine lintegral_mono fun s => ?_
            refine (ENNReal.rpow_le_rpow (hGb i j s) (by norm_num)).trans
              ((SDE.sq_add2 _ _).trans (le_of_eq ?_))
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; ring
        _ = 2 * le ^ (2 : ℝ) * I2 + 2 * ∫⁻ s in Set.Icc (0 : ℝ) t',
              eLpNorm' (c j s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ) := by
            rw [lintegral_add_left' ((hXm.pow_const _).const_mul _),
              lintegral_const_mul'' _ (hXm.pow_const _), lintegral_const_mul'' _ (hCm.pow_const _)]
        _ ≤ 2 * le ^ (2 : ℝ) * I2 + 2 * β j :=
            add_le_add le_rfl (mul_le_mul_right (lintegral_mono_set hsub) _)
    calc eLpNorm' (x t') ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)
        ≤ (0 + (∫⁻ s in Set.Icc (0 : ℝ) t', eLpNorm' (fun ω => A s.toNNReal ω *ᵥ x s.toNNReal ω
            + a s.toNNReal ω) ((2 * k : ℕ) : ℝ) P)
            + ∑ i, ∑ j, (mc * ∫⁻ s in Set.Icc (0 : ℝ) t', eLpNorm' (fun ω =>
              (C j s.toNNReal ω *ᵥ x s.toNNReal ω + c j s.toNNReal ω) i) ((2 * k : ℕ) : ℝ) P
                ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [zero_add]; exact ENNReal.rpow_le_rpow hg (by norm_num)
      _ ≤ 3 * ((0 : ℝ≥0∞) ^ (2 : ℝ) + _ + _) := SDE.sq_add3 _ _ _
      _ ≤ 3 * (0 + (2 * le ^ (2 : ℝ) * ENNReal.ofReal T * I2 + 2 * α)
            + ((n * d : ℕ) : ℝ≥0∞) * ∑ _i : ι, ∑ j, mc * (2 * le ^ (2 : ℝ) * I2 + 2 * β j)) := by
          rw [ENNReal.zero_rpow_of_pos (by norm_num)]
          refine mul_le_mul_right (add_le_add (add_le_add le_rfl hI1) ?_) _
          refine (SDE.sq_sum2 _).trans ?_
          simp only [Fintype.card_fin]
          exact mul_le_mul_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            hI3 i j) _
      _ = A0 + K1 * I2 := by
          simp only [hA0, hK1, mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, zero_add]
          push_cast
          ring

  obtain ⟨C0, hC0, hC0b⟩ := SDE.eLp_bdd_of_momBdd k hk (hm (2 * k))
  have hg := SDE.gronwall_enn (T := T)
    (f := fun s : ℝ => eLpNorm' (x s.toNNReal) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)) hK1t
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC0 : C0 ^ (2 : ℝ) ≠ ⊤)
    (fun s hs => ENNReal.rpow_le_rpow (hC0b _ (Real.toNNReal_le_iff_le_coe.2 hs.2)) (by norm_num))
    (fun s hs => by
      have := hrec s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
      rwa [Real.coe_toNNReal s hs.1] at this)
  have hft := hg t ⟨t.2, by exact_mod_cast ht⟩
  simp only [Real.toNNReal_coe] at hft
  have hA0le : A0 ≤ K0 * (α + ∑ j, β j) := by
    calc A0 = 3 * (2 * α + ((n * d : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * (mc * 2)) * ∑ j, β j) := by
          simp only [hA0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ 3 * ((2 + ((n * d : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * (mc * 2))) * (α + ∑ j, β j)) :=
          mul_le_mul_right (SDE.mul_add_le_mul _ _ _ _) _
      _ = K0 * (α + ∑ j, β j) := by rw [hK0]; ring
  have hsumt : ∑ j, β j ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => hCfin j
  have hK0t : K0 ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨by simp,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)))⟩)
  have hfin : K0 * Ex * (α + ∑ j, β j) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK0t ENNReal.ofReal_ne_top)
      (ENNReal.add_ne_top.2 ⟨hαt, hsumt⟩)
  have hmain : (eLpNorm' (x t) ((2 * k : ℕ) : ℝ) P ^ (2 : ℝ)).toReal
      ≤ (K0 * Ex).toReal * (α.toReal + ∑ j, (β j).toReal) := by
    rw [← ENNReal.toReal_sum (fun j _ => hCfin j), ← ENNReal.toReal_add hαt hsumt,
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono hfin (hft.trans ?_)
    calc A0 * Ex ≤ K0 * (α + ∑ j, β j) * Ex := mul_le_mul_left hA0le _
      _ = K0 * Ex * (α + ∑ j, β j) := by ring

  rw [SDE.real_sq_eq k hk (SDE.prog_aesm hxp t)]
  have eA : ∫ s in Set.Icc (0 : ℝ) T, (∫ ω, ‖a s.toNNReal ω‖ ^ (2 * k) ∂P) ^ (1 / (2 * k : ℝ))
      = (∫⁻ s in Set.Icc (0 : ℝ) T, eLpNorm' (a s.toNNReal) ((2 * k : ℕ) : ℝ) P).toReal := by
    rw [integral_congr_ae (Eventually.of_forall fun s => SDE.real_root_eq k (SDE.prog_aesm hap _))]
    have hm' := SDE.aemeas_time_eLp (P := P) hap (le_refl T) ((2 * k : ℕ) : ℝ)
    exact integral_toReal hm' (ae_lt_top' hm' hAfin)
  have eC : ∀ j, ∫ s in Set.Icc (0 : ℝ) T, (∫ ω, ‖c j s.toNNReal ω‖ ^ (2 * k) ∂P) ^ (1 / (k : ℝ))
      = (β j).toReal := by
    intro j
    rw [integral_congr_ae (Eventually.of_forall fun s => SDE.real_sq_eq k hk (SDE.prog_aesm (hcp j) _))]
    have hm' := (SDE.aemeas_time_eLp (P := P) (hcp j) (le_refl T) ((2 * k : ℕ) : ℝ)).pow_const (2 : ℝ)
    exact integral_toReal hm' (ae_lt_top' hm' (hCfin j))
  rw [eA, Finset.sum_congr rfl fun j _ => eC j]
  convert hmain using 3
  rw [hα, ← ENNReal.toReal_rpow, Real.rpow_two]

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {ι : Type*} [Fintype ι]
  (hB : Peng1990.SMP.IsStdBrownian P B) {L : ℝ} (A : ℝ≥0 → Ω → Matrix ι ι ℝ) (C : Fin d → ℝ≥0 → Ω → Matrix ι ι ℝ)
  (hA : ∀ (i i' : ι), IsStronglyProgressive (Peng1990.SMP.brownianFiltration hB) fun (s : ℝ≥0) (ω : Ω) => A s ω i i')
  (hC :
    ∀ (j : Fin d) (i i' : ι),
      IsStronglyProgressive (Peng1990.SMP.brownianFiltration hB) fun (s : ℝ≥0) (ω : Ω) => C j s ω i i')
  (hAb : ∀ (s : ℝ≥0) (ω : Ω) (i i' : ι), |A s ω i i'| ≤ L)
  (hCb : ∀ (j : Fin d) (s : ℝ≥0) (ω : Ω) (i i' : ι), |C j s ω i i'| ≤ L) (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, ∀ (a : ℝ≥0 → Ω → ι → ℝ) (c : Fin d → ℝ≥0 → Ω → ι → ℝ) (x : ℝ≥0 → Ω → ι → ℝ),
      AllLmF (brownianFiltration hB) P T a → (∀ j, AllLmF (brownianFiltration hB) P T (c j)) →
      SolvesSDE (brownianFiltration hB) P T B 0 (fun s ω z => A s ω *ᵥ z + a s ω)
        (fun j s ω z => C j s ω *ᵥ z + c j s ω) x →
      ∀ t ≤ T, (∫ ω, ‖x t ω‖ ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤
        K * ((∫ s in Set.Icc (0 : ℝ) T,
                (∫ ω, ‖a s.toNNReal ω‖ ^ (2 * k) ∂P) ^ (1 / (2 * k : ℝ))) ^ 2
          + ∑ j, ∫ s in Set.Icc (0 : ℝ) T,
                (∫ ω, ‖c j s.toNNReal ω‖ ^ (2 * k) ∂P) ^ (1 / (k : ℝ))) := by
  apply Peng1990.SMP.linear_sde_moment <;> assumption

