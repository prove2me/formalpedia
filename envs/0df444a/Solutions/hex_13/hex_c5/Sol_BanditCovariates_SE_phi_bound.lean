-- Prove2me | solution 1 for BanditCovariates.SE.phi_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:21:47.848632+00:00
-- url     : https://prove2.me/submissions/66920319-4865-4fdc-a3aa-6a4875133044

import Mathlib
import Definitions.hex_f5.hex_a8.Def_BanditCovariates_SE_Setting
import Definitions.hex_f0.hex_cf.Def_BanditCovariates_SE_MartingaleDifference

open MeasureTheory ProbabilityTheory

namespace AzumaAux

lemma hoeff_det {a b : ℝ} (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b) (l : ℝ) :
    (b * Real.exp (l * a) - a * Real.exp (l * b)) / (b - a) ≤
      Real.exp (l ^ 2 * (b - a) ^ 2 / 8) := by
  have hba : 0 < b - a := sub_pos.2 hab
  set p : ℝ := b / (b - a)
  set q : ℝ := -a / (b - a)
  have hp : 0 ≤ p := div_nonneg hb hba.le
  have hq : 0 ≤ q := div_nonneg (by linarith) hba.le
  have hpq : p + q = 1 := by simp only [p, q]; field_simp; ring
  let μ : Measure ℝ := ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]
  have hbd : ∀ᵐ x ∂μ, id x ∈ Set.Icc a b := by
    simp only [μ, ae_add_measure_iff]
    constructor
    · exact (Measure.ae_smul_measure (by simp [hab.le]) _)
    · exact (Measure.ae_smul_measure (by simp [hab.le]) _)
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = p * f a + q * f b := by
    intro f
    simp only [μ]
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
  have hmean : μ[id] = 0 := by
    rw [hint]; simp only [id, p, q]; field_simp; ring
  have key := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ)
    measurable_id.aemeasurable hbd hmean).mgf_le l
  rw [mgf, hint] at key
  convert key using 1
  · simp only [id, p, q]; field_simp; ring_nf
  · congr 1
    have : ((‖b - a‖₊ : NNReal) : ℝ) = b - a := by
      rw [coe_nnnorm, Real.norm_eq_abs, abs_of_pos hba]
    push_cast [this]; ring


lemma exp_le_affine {a b : ℝ} (hab : a < b) (l x : ℝ) (hx : a ≤ x ∧ x ≤ b) :
    Real.exp (l * x) ≤ (b * Real.exp (l * a) - a * Real.exp (l * b)) / (b - a) +
      (Real.exp (l * b) - Real.exp (l * a)) / (b - a) * x := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h := convexOn_exp.2 (Set.mem_univ (l * a)) (Set.mem_univ (l * b))
    (div_nonneg (sub_nonneg.2 hx.2) hba.le) (div_nonneg (sub_nonneg.2 hx.1) hba.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at h
  have e : (b - x) / (b - a) * (l * a) + (x - a) / (b - a) * (l * b) = l * x := by
    field_simp; ring
  rw [e] at h
  refine h.trans_eq ?_
  field_simp; ring

lemma integrable_exp_of_bdd {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} (hab : a < b)
    {X : Ω → ℝ} (hXm : Measurable X) (hXi : Integrable X P)
    (hb : ∀ᵐ ω ∂P, a ≤ X ω ∧ X ω ≤ b) (l : ℝ) :
    Integrable (fun ω ↦ Real.exp (l * X ω)) P := by
  refine Integrable.mono' ((integrable_const ((b * Real.exp (l * a) - a * Real.exp (l * b)) /
    (b - a))).add (hXi.const_mul ((Real.exp (l * b) - Real.exp (l * a)) / (b - a))))
    (Real.measurable_exp.comp (hXm.const_mul l)).aestronglyMeasurable ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_le_affine hab l _ hω

lemma condExp_exp_le {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ} (hab : a < b)
    {X : Ω → ℝ} (hXm : Measurable X) (hXi : Integrable X P)
    (hb : ∀ᵐ ω ∂P, a ≤ X ω ∧ X ω ≤ b) (hc : P[X | m] =ᵐ[P] 0) (l : ℝ) :
    P[fun ω ↦ Real.exp (l * X ω) | m] ≤ᵐ[P]
      fun _ ↦ (b * Real.exp (l * a) - a * Real.exp (l * b)) / (b - a) := by
  set α := (b * Real.exp (l * a) - a * Real.exp (l * b)) / (b - a)
  set β := (Real.exp (l * b) - Real.exp (l * a)) / (b - a)
  have h1 := condExp_mono (m := m) (integrable_exp_of_bdd hab hXm hXi hb l)
    ((integrable_const α).add (hXi.smul β))
    (show (fun ω ↦ Real.exp (l * X ω)) ≤ᵐ[P] (fun _ ↦ α) + β • X by
      filter_upwards [hb] with ω hω
      exact exp_le_affine hab l _ hω)
  have h2 : P[(fun _ ↦ α) + β • X | m] =ᵐ[P] (fun _ ↦ α) + β • P[X | m] := by
    filter_upwards [condExp_add (m := m) (integrable_const α) (hXi.smul β),
      condExp_smul (m := m) β X] with ω h h'
    rw [h, Pi.add_apply, h']
    simp [condExp_const hm]
  filter_upwards [h1, h2, hc] with ω h1 h2 hc
  rw [h2] at h1
  simpa [hc] using h1

lemma one_le_condExp_exp {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ} (hab : a < b)
    {X : Ω → ℝ} (hXm : Measurable X) (hXi : Integrable X P)
    (hb : ∀ᵐ ω ∂P, a ≤ X ω ∧ X ω ≤ b) (hc : P[X | m] =ᵐ[P] 0) (l : ℝ) :
    (fun _ ↦ (1 : ℝ)) ≤ᵐ[P] P[fun ω ↦ Real.exp (l * X ω) | m] := by
  have h1 := condExp_mono (m := m) ((integrable_const (1 : ℝ)).add (hXi.smul l))
    (integrable_exp_of_bdd hab hXm hXi hb l)
    (show (fun _ ↦ (1 : ℝ)) + l • X ≤ᵐ[P] (fun ω ↦ Real.exp (l * X ω)) from
      ae_of_all _ fun ω ↦ by
        simpa [add_comm] using Real.add_one_le_exp (l * X ω))
  have h2 : P[(fun _ ↦ (1 : ℝ)) + l • X | m] =ᵐ[P] (fun _ ↦ (1 : ℝ)) + l • P[X | m] := by
    filter_upwards [condExp_add (m := m) (integrable_const (1 : ℝ)) (hXi.smul l),
      condExp_smul (m := m) l X] with ω h h'
    rw [h, Pi.add_apply, h']
    simp [condExp_const hm]
  filter_upwards [h1, h2, hc] with ω h1 h2 hc
  rw [h2] at h1
  simpa [hc] using h1


open BanditCovariates.SE in
/-- The exponential bound for a fixed `l > 0`. -/
lemma main_bound {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (Z : ℕ → Ω → ℝ) (hZ : MartingaleDifference P ℱ Z) (a b : ℝ) (hab : a < b)
    (hbound : ∀ n, ∀ᵐ ω ∂P, a ≤ Z n ω ∧ Z n ω ≤ b)
    (η : ℝ) (t : ℕ) (ht : 1 ≤ t) (l : ℝ) (hl : 0 < l) :
    P.real {ω | ∃ s ∈ Finset.Icc 1 t, η ≤ ∑ r ∈ Finset.range s, Z r ω} ≤
      Real.exp (-(l * η)) * Real.exp (l ^ 2 * (b - a) ^ 2 / 8) ^ t := by
  -- a ≤ 0 ≤ b
  have hint0 := hZ.initial_mean
  have hlo : a ≤ 0 := by
    have : ∫ _ : Ω, a ∂P ≤ ∫ ω, Z 0 ω ∂P :=
      integral_mono_ae (integrable_const a) (hZ.integrable 0)
        (by filter_upwards [hbound 0] with ω h using h.1)
    simpa [hint0] using this
  have hhi : 0 ≤ b := by
    have : ∫ ω, Z 0 ω ∂P ≤ ∫ _ : Ω, b ∂P :=
      integral_mono_ae (hZ.integrable 0) (integrable_const b)
        (by filter_upwards [hbound 0] with ω h using h.2)
    simpa [hint0] using this
  set α := (b * Real.exp (l * a) - a * Real.exp (l * b)) / (b - a) with hα
  set β := (Real.exp (l * b) - Real.exp (l * a)) / (b - a)
  set c := Real.exp (l ^ 2 * (b - a) ^ 2 / 8)
  have hαc : α ≤ c := hoeff_det hab hlo hhi l
  have hall : ∀ᵐ ω ∂P, ∀ n, a ≤ Z n ω ∧ Z n ω ≤ b := ae_all_iff.2 hbound
  let M : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (l * ∑ r ∈ Finset.range (k + 1), Z r ω)
  let E : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (l * Z (k + 1) ω)
  have hMnn : ∀ k ω, 0 ≤ M k ω := fun k ω ↦ (Real.exp_pos _).le
  have hME : ∀ k, M (k + 1) = M k * E k := by
    intro k; funext ω
    simp only [M, E, Pi.mul_apply, Finset.sum_range_succ _ (k + 1), mul_add, Real.exp_add]
  have hMsm : ∀ k, StronglyMeasurable[ℱ k] (M k) := by
    intro k
    refine (Real.measurable_exp.comp (Measurable.const_mul ?_ l)).stronglyMeasurable
    refine Finset.measurable_sum _ fun r hr ↦ ?_
    simp only [Finset.mem_range] at hr
    exact ((hZ.adapted r).mono (ℱ.mono (by omega))).measurable
  have hMm : ∀ k, Measurable (M k) := fun k ↦ ((hMsm k).mono (ℱ.le k)).measurable
  have hMi : ∀ k, Integrable (M k) P := by
    intro k
    refine Integrable.of_mem_Icc 0 (Real.exp (l * ((k + 1 : ℕ) * b))) (hMm k).aemeasurable ?_
    filter_upwards [hall] with ω hω
    refine ⟨hMnn k ω, Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl.le)⟩
    calc ∑ r ∈ Finset.range (k + 1), Z r ω ≤ ∑ r ∈ Finset.range (k + 1), b :=
          Finset.sum_le_sum fun r _ ↦ (hω r).2
      _ = _ := by simp
  have hEi : ∀ k, Integrable (E k) P := fun k ↦
    integrable_exp_of_bdd hab (hZ.measurable _) (hZ.integrable _) (hbound _) l
  have hcond : ∀ k, P[M (k + 1) | ℱ k] =ᵐ[P] M k * P[E k | ℱ k] := by
    intro k
    rw [hME]
    exact condExp_mul_of_stronglyMeasurable_left (hMsm k) (hME k ▸ hMi (k + 1)) (hEi k)
  have hEup : ∀ k, P[E k | ℱ k] ≤ᵐ[P] fun _ ↦ α := fun k ↦ by
    rw [hα]
    exact condExp_exp_le (ℱ.le k) hab (hZ.measurable (k + 1)) (hZ.integrable (k + 1)) (hbound (k + 1))
      (hZ.next_mean k) l
  have hElo : ∀ k, (fun _ ↦ (1 : ℝ)) ≤ᵐ[P] P[E k | ℱ k] := fun k ↦
    one_le_condExp_exp (ℱ.le k) hab (hZ.measurable (k + 1)) (hZ.integrable (k + 1))
      (hbound (k + 1)) (hZ.next_mean k) l
  -- submartingale
  have hsub : Submartingale M ℱ P := by
    refine submartingale_nat (fun k ↦ hMsm k) hMi fun k ↦ ?_
    filter_upwards [hcond k, hElo k] with ω h1 h2
    rw [h1, Pi.mul_apply]
    exact le_mul_of_one_le_right (hMnn k ω) h2
  -- expectation bound
  have hexp : ∀ k, ∫ ω, M k ω ∂P ≤ c ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      have h0 : ∫ ω, M 0 ω ∂P ≤ ∫ ω, α + β * Z 0 ω ∂P := by
        refine integral_mono_ae (hMi 0) ((integrable_const α).add ((hZ.integrable 0).const_mul β)) ?_
        filter_upwards [hbound 0] with ω hω
        simpa [M] using exp_le_affine hab l (Z 0 ω) hω
      rw [integral_add (integrable_const α) ((hZ.integrable 0).const_mul β), integral_const_mul,
        hint0] at h0
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero] at h0
      simpa using h0.trans hαc
    | succ k ih =>
      have hcα : (0 : ℝ) ≤ α := le_trans zero_le_one
        (by
          have := (hElo 0).trans (hEup 0)
          obtain ⟨ω, hω⟩ := this.exists
          exact hω)
      calc ∫ ω, M (k + 1) ω ∂P = ∫ ω, P[M (k + 1) | ℱ k] ω ∂P := (integral_condExp (ℱ.le k)).symm
        _ = ∫ ω, (M k * P[E k | ℱ k]) ω ∂P := integral_congr_ae (hcond k)
        _ ≤ ∫ ω, M k ω * α ∂P := by
          refine integral_mono_ae ((integrable_condExp).congr (hcond k)) ((hMi k).mul_const α) ?_
          filter_upwards [hEup k] with ω h
          exact mul_le_mul_of_nonneg_left h (hMnn k ω)
        _ = (∫ ω, M k ω ∂P) * α := integral_mul_const _ _
        _ ≤ c ^ (k + 1) * c := mul_le_mul ih hαc hcα (pow_nonneg (Real.exp_pos _).le _)
        _ = c ^ (k + 1 + 1) := (pow_succ _ _).symm
  -- Doob
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  set ε : NNReal := ⟨Real.exp (l * η), (Real.exp_pos _).le⟩
  have hdoob := maximal_ineq hsub (fun k ω ↦ hMnn k ω) (ε := ε) n
  set B := {ω | (ε : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    fun k ↦ M k ω}
  have hsubset : {ω | ∃ s ∈ Finset.Icc 1 (n + 1), η ≤ ∑ r ∈ Finset.range s, Z r ω} ⊆ B := by
    rintro ω ⟨s, hs, hη⟩
    simp only [Finset.mem_Icc] at hs
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    show Real.exp (l * η) ≤ _
    refine le_trans ?_ (Finset.le_sup' (fun k ↦ M k ω) (Finset.mem_range.2 (by omega : k < n + 1)))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hη hl.le)
  have hIB : ∫ ω in B, M n ω ∂P ≤ ∫ ω, M n ω ∂P :=
    setIntegral_le_integral (hMi n) (ae_of_all _ fun ω ↦ hMnn n ω)
  have hreal : (ε : ℝ) * P.real B ≤ ∫ ω in B, M n ω ∂P := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict
        (ae_of_all _ fun ω ↦ hMnn n ω))] at this
  have hεpos : (0 : ℝ) < ε := Real.exp_pos _
  calc P.real _ ≤ P.real B := measureReal_mono hsubset
    _ ≤ (∫ ω, M n ω ∂P) / ε := by
      rw [le_div_iff₀ hεpos, mul_comm]; exact hreal.trans hIB
    _ ≤ c ^ (n + 1) / ε := by gcongr; exact hexp n
    _ = Real.exp (-(l * η)) * c ^ (n + 1) := by
      show c ^ (n + 1) / Real.exp (l * η) = _
      rw [Real.exp_neg]; ring

end AzumaAux

open BanditCovariates.SE in
theorem azuma_maximal_copy {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (Z : ℕ → Ω → ℝ)
    (hZ : MartingaleDifference P ℱ Z) (a b : ℝ) (hab : a < b)
    (hbound : ∀ n, ∀ᵐ ω ∂P, a ≤ Z n ω ∧ Z n ω ≤ b)
    (η : ℝ) (hη : 0 < η) (t : ℕ) (ht : 1 ≤ t) :
    P.real {ω | ∃ s ∈ Finset.Icc 1 t,
      η ≤ ∑ r ∈ Finset.range s, Z r ω} ≤
      Real.exp (-2 * η ^ 2 / ((t : ℝ) * (b - a) ^ 2)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hD : 0 < (t : ℝ) * (b - a) ^ 2 := by positivity
  refine (AzumaAux.main_bound ℱ Z hZ a b hab hbound η t ht (4 * η / ((t : ℝ) * (b - a) ^ 2))
    (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  field_simp
  ring

open BanditCovariates.SE in
theorem lemma_A_1_copy {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (Z : ℕ → Ω → ℝ)
    (hZ : MartingaleDifference P ℱ Z) (a b : ℝ) (hab : a < b)
    (hbound : ∀ n, ∀ᵐ ω ∂P, a ≤ Z n ω ∧ Z n ω ≤ b)
    (δ : ℝ) (hδ : 0 < δ) (T : ℕ) (hT : 1 ≤ T) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 T,
      Real.sqrt ((2 * (b - a) ^ 2 / (t : ℝ)) *
        Real.log ((4 * (T : ℝ)) / (δ * (t : ℝ)))) ≤
          (∑ s ∈ Finset.range t, Z s ω) / (t : ℝ)} ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact measureReal_le_one.trans hδ1
  push Not at hδ1
  have hba : 0 < b - a := sub_pos.2 hab
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set K := Nat.log 2 T with hK
  have hKT : 2 ^ K ≤ T := Nat.pow_log_le_self 2 (by omega)
  set L : ℕ → ℝ := fun k => Real.log (2 * T / (δ * 2 ^ k)) with hL
  set η : ℕ → ℝ := fun k => Real.sqrt (2 * (b - a) ^ 2 * 2 ^ k * L k) with hη
  have hLpos : ∀ k ≤ K, 0 < L k := by
    intro k hk
    have h1 : (2 : ℝ) ^ k ≤ T := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk).trans hKT
    apply Real.log_pos
    rw [one_lt_div (by positivity)]
    nlinarith [pow_pos (two_pos (α := ℝ)) k]
  have hsub : {ω | ∃ t ∈ Finset.Icc 1 T,
      Real.sqrt ((2 * (b - a) ^ 2 / (t : ℝ)) *
        Real.log ((4 * (T : ℝ)) / (δ * (t : ℝ)))) ≤
          (∑ s ∈ Finset.range t, Z s ω) / (t : ℝ)} ⊆
      ⋃ k ∈ Finset.range (K + 1), {ω | ∃ s ∈ Finset.Icc 1 (2 ^ (k + 1)),
        η k ≤ ∑ r ∈ Finset.range s, Z r ω} := by
    rintro ω ⟨t, ht, hle⟩
    rw [Finset.mem_Icc] at ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    set k := Nat.log 2 t
    have hkt : 2 ^ k ≤ t := Nat.pow_log_le_self 2 (by omega)
    have htk : t < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
    have hkK : k ≤ K := Nat.log_mono_right ht.2
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨k, by omega, t, Finset.mem_Icc.2 ⟨ht.1, htk.le⟩, ?_⟩
    rw [le_div_iff₀ htpos] at hle
    have hkt' : (2 : ℝ) ^ k ≤ t := by exact_mod_cast hkt
    have htk' : (t : ℝ) ≤ 2 * 2 ^ k := by
      have : t ≤ 2 * 2 ^ k := by rw [pow_succ] at htk; omega
      exact_mod_cast this
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    have hLk := hLpos k hkK
    have hLle : L k ≤ Real.log (4 * T / (δ * t)) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hδ hTpos]
    have heq : Real.sqrt (2 * (b - a) ^ 2 / t * Real.log (4 * T / (δ * t))) * t =
        Real.sqrt (2 * (b - a) ^ 2 * t * Real.log (4 * T / (δ * t))) := by
      have h := Real.sqrt_mul' (2 * (b - a) ^ 2 / t * Real.log (4 * T / (δ * t)))
        (sq_nonneg (t : ℝ))
      rw [Real.sqrt_sq htpos.le] at h
      rw [← h]
      congr 1; field_simp
    rw [heq] at hle
    refine le_trans ?_ hle
    apply Real.sqrt_le_sqrt
    have : 0 ≤ 2 * (b - a) ^ 2 := by positivity
    have := mul_le_mul hkt' hLle hLk.le htpos.le
    nlinarith
  calc _ ≤ P.real (⋃ k ∈ Finset.range (K + 1), {ω | ∃ s ∈ Finset.Icc 1 (2 ^ (k + 1)),
        η k ≤ ∑ r ∈ Finset.range s, Z r ω}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.range (K + 1), P.real {ω | ∃ s ∈ Finset.Icc 1 (2 ^ (k + 1)),
        η k ≤ ∑ r ∈ Finset.range s, Z r ω} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (K + 1), δ / (2 * T) * 2 ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkK : k ≤ K := by rw [Finset.mem_range] at hk; omega
      have hLk := hLpos k hkK
      have hp : (0 : ℝ) < 2 ^ k := by positivity
      have hηpos : 0 < η k := Real.sqrt_pos.2 (by positivity)
      refine (azuma_maximal_copy P ℱ Z hZ a b hab hbound (η k) hηpos (2 ^ (k + 1))
        (Nat.one_le_two_pow)).trans ?_
      have hsq : η k ^ 2 = 2 * (b - a) ^ 2 * 2 ^ k * L k := Real.sq_sqrt (by positivity)
      rw [hsq]
      have : -2 * (2 * (b - a) ^ 2 * 2 ^ k * L k) / (((2 ^ (k + 1) : ℕ) : ℝ) * (b - a) ^ 2)
          = -(2 * L k) := by
        push_cast; rw [pow_succ]; field_simp; ring
      rw [this]
      refine (Real.exp_le_exp.2 (by linarith : -(2 * L k) ≤ -L k)).trans (le_of_eq ?_)
      rw [hL]
      simp only
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    _ = δ / (2 * T) * (2 ^ (K + 1) - 1) := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
    _ ≤ δ := by
      have : (2 : ℝ) ^ K ≤ T := by exact_mod_cast hKT
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_succ]
      nlinarith

namespace PhiBoundAux

open BanditCovariates.SE

/-- The filtration generated by all rewards with pull index at most `n`. -/
noncomputable def rewardFiltration {Ω : Type*} {m : MeasurableSpace Ω} {K : ℕ}
    (Y : Fin (K + 1) → ℕ → Ω → ℝ) (hY : ∀ i k, Measurable (Y i k)) : Filtration ℕ m where
  seq n := ⨆ p ∈ {p : Fin (K + 1) × ℕ | p.2 ≤ n}, MeasurableSpace.comap (Y p.1 p.2) inferInstance
  mono' a b hab := by
    refine iSup₂_mono' fun p hp => ⟨p, le_trans hp hab, le_rfl⟩
  le' n := iSup₂_le fun p _ => (hY p.1 p.2).comap_le

/-- The σ-algebra generated by all rewards with pull index exactly `n`. -/
noncomputable def layer {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (Y : Fin (K + 1) → ℕ → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ p ∈ {p : Fin (K + 1) × ℕ | p.2 = n}, MeasurableSpace.comap (Y p.1 p.2) inferInstance

end PhiBoundAux

open BanditCovariates.SE in
theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (K : ℕ) (hK : 1 ≤ K)
    (Y : Fin (K + 1) → ℕ → Ω → ℝ) (f : Fin (K + 1) → ℝ)
    (hmodel : RegretBandits.Stochastic.IsStochasticBandit P Y f)
    (hbounded : ∀ i k, ∀ᵐ ω ∂P, Y i k ω ∈ Set.Icc (0 : ℝ) 1)
    (hordered : Monotone f)
    (hbest : ∀ i, i ≠ Fin.last K → f i < f (Fin.last K))
    (j : Fin (K + 1)) (hj : j ≠ Fin.last K)
    (T τ : ℕ) (hT : 1 ≤ T) (hτ : 1 ≤ τ) (γ : ℝ) (hγ : 1 ≤ γ) :
    P.real {ω | ∃ s ∈ Finset.Icc 1 τ,
      estimatedGap Y j s ω ≤ -γ * U s T} ≤
      4 * (τ : ℝ) / (T : ℝ) := by
  set L := Fin.last K
  set c : ℝ := f j - f L with hc
  set Z : ℕ → Ω → ℝ := fun k ω => Y j k ω - Y L k ω - c with hZdef
  set ℱ := PhiBoundAux.rewardFiltration Y hmodel.measurable
  have hYint : ∀ i k, Integrable (Y i k) P := fun i k =>
    (hmodel.identDistrib i k).integrable_iff.2 (hmodel.integrable i)
  have hYmean : ∀ i k, ∫ ω, Y i k ω ∂P = f i := fun i k =>
    ((hmodel.identDistrib i k).integral_eq).trans (hmodel.mean i)
  have hZint : ∀ k, Integrable (Z k) P := fun k =>
    ((hYint j k).sub (hYint L k)).sub (integrable_const c)
  have hZmean : ∀ k, ∫ ω, Z k ω ∂P = 0 := by
    intro k
    simp only [Z]
    rw [integral_sub ?_ (integrable_const c), integral_sub (hYint j k) (hYint L k), hYmean,
      hYmean]
    · simp [hc]
    · exact (hYint j k).sub (hYint L k)
  have hYmeas_le : ∀ i k n, k ≤ n → Measurable[ℱ n] (Y i k) := by
    intro i k n hkn
    refine Measurable.mono (comap_measurable (Y i k)) ?_ le_rfl
    exact le_iSup₂ (f := fun (p : Fin (K + 1) × ℕ) (_ : p ∈ {p : Fin (K + 1) × ℕ | p.2 ≤ n}) =>
      MeasurableSpace.comap (Y p.1 p.2) inferInstance) (i, k) hkn
  have hMD : MartingaleDifference P ℱ Z := by
    refine ⟨fun n => ?_, hZint, fun n => ?_, hZmean 0, fun n => ?_⟩
    · exact ((hmodel.measurable j n).sub (hmodel.measurable L n)).sub measurable_const
    · exact (((hYmeas_le j n n le_rfl).sub (hYmeas_le L n n le_rfl)).sub
        measurable_const).stronglyMeasurable
    · have hle₁ : PhiBoundAux.layer Y (n + 1) ≤ m := iSup₂_le fun p _ => (hmodel.measurable p.1 p.2).comap_le
      have hind : Indep (PhiBoundAux.layer Y (n + 1)) (ℱ n) P := by
        have := indep_iSup_of_disjoint (m := fun p : Fin (K + 1) × ℕ =>
            MeasurableSpace.comap (Y p.1 p.2) inferInstance)
          (fun p => (hmodel.measurable p.1 p.2).comap_le) hmodel.indep
          (S := {p : Fin (K + 1) × ℕ | p.2 = n + 1}) (T := {p : Fin (K + 1) × ℕ | p.2 ≤ n})
          (by
            rw [Set.disjoint_left]
            intro p h1 h2
            simp only [Set.mem_ofPred_eq] at h1 h2
            omega)
        exact this
      have hY1 : ∀ i, Measurable[PhiBoundAux.layer Y (n + 1)] (Y i (n + 1)) := by
        intro i
        refine Measurable.mono (comap_measurable (Y i (n + 1))) ?_ le_rfl
        exact le_iSup₂ (f := fun (p : Fin (K + 1) × ℕ)
          (_ : p ∈ {p : Fin (K + 1) × ℕ | p.2 = n + 1}) =>
          MeasurableSpace.comap (Y p.1 p.2) inferInstance) (i, n + 1) rfl
      have hsm : StronglyMeasurable[PhiBoundAux.layer Y (n + 1)] (Z (n + 1)) :=
        (((hY1 j).sub (hY1 L)).sub measurable_const).stronglyMeasurable
      filter_upwards [condExp_indep_eq hle₁ (ℱ.le n) hsm hind] with ω hω
      rw [hω, hZmean]
      rfl
  have hab : -1 - c < 1 - c := by linarith
  have hbd : ∀ n, ∀ᵐ ω ∂P, -1 - c ≤ Z n ω ∧ Z n ω ≤ 1 - c := by
    intro n
    filter_upwards [hbounded j n, hbounded L n] with ω h1 h2
    simp only [Set.mem_Icc] at h1 h2
    simp only [Z]
    constructor <;> linarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hτpos : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hδ : (0 : ℝ) < 4 * τ / T := by positivity
  have key := lemma_A_1_copy P ℱ Z hMD (-1 - c) (1 - c) hab hbd (4 * τ / T) hδ τ hτ
  refine le_trans (measureReal_mono ?_) key
  rintro ω ⟨s, hs, hle⟩
  refine ⟨s, hs, ?_⟩
  have hspos : (0 : ℝ) < s := by
    have := (Finset.mem_Icc.1 hs).1
    exact_mod_cast this
  have hgap : 0 ≤ -c := by have := hbest j hj; simp only [hc]; linarith
  have hsum : (∑ r ∈ Finset.range s, Z r ω) / s = -estimatedGap Y j s ω - c := by
    simp only [Z, estimatedGap, RegretBandits.Stochastic.sampleMean, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [hsum]
  have hlog : Real.log (4 * (τ : ℝ) / (4 * τ / T * s)) = Real.log (T / s) := by
    congr 1; field_simp
  rw [hlog]
  have hUle : Real.sqrt (2 * (1 - c - (-1 - c)) ^ 2 / s * Real.log (T / s)) ≤ γ * U s T := by
    have hlb : Real.log (T / s) ≤ logbar (T / s) := le_max_left _ _
    have hlb1 : 1 ≤ logbar (T / s) := le_max_right _ _
    have h8 : Real.sqrt (2 * (1 - c - (-1 - c)) ^ 2 / s * Real.log (T / s)) ≤ U s T := by
      unfold U
      have h4 : (1 - c - (-1 - c)) ^ 2 = 4 := by ring
      calc Real.sqrt (2 * (1 - c - (-1 - c)) ^ 2 / s * Real.log (T / s))
          ≤ Real.sqrt (2 ^ 2 * (2 * logbar (T / s) / s)) := by
            apply Real.sqrt_le_sqrt
            rw [h4]
            calc 2 * 4 / (s : ℝ) * Real.log (T / s) = 8 * Real.log (T / s) / s := by ring
              _ ≤ 8 * logbar (T / s) / s := by gcongr
              _ = 2 ^ 2 * (2 * logbar (T / s) / s) := by ring
        _ = 2 * Real.sqrt (2 * logbar (T / s) / s) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hU0 : 0 ≤ U s T := by unfold U; positivity
    nlinarith
  linarith
