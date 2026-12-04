-- Prove2me | solution 1 for ThreshRankBIS.lemma_9_counting
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:39:50.297139+00:00
-- url     : https://prove2.me/submissions/ab1341d2-96f6-4e02-b4d4-b6bb29bfea73

import Mathlib
import Definitions.hex_ca.hex_fd.Def_ThreshRankBIS_unionTrial

section
set_option autoImplicit false
open Finset MeasureTheory ProbabilityTheory

namespace ThreshRankBIS.Dev.L9b
open ThreshRankBIS
open scoped ENNReal

variable {Ω : Type}

noncomputable def tau (Y : ℕ → Ω → Bool) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ r, Y r ω = true then Nat.find h + 1 else 0

lemma tau_eq_succ (Y : ℕ → Ω → Bool) (ω : Ω) (m : ℕ) :
    tau Y ω = m + 1 ↔ Y m ω = true ∧ ∀ r < m, Y r ω = false := by
  classical
  unfold tau
  constructor
  · intro h
    split_ifs at h with hex
    have hf : Nat.find hex = m := by omega
    rw [Nat.find_eq_iff] at hf
    exact ⟨hf.1, fun r hr => by simpa using hf.2 r hr⟩
  · rintro ⟨h1, h2⟩
    have hex : ∃ r, Y r ω = true := ⟨m, h1⟩
    rw [dif_pos hex]
    have : Nat.find hex = m := (Nat.find_eq_iff hex).mpr ⟨h1, fun r hr => by simp [h2 r hr]⟩
    rw [this]

lemma tau_eq_zero (Y : ℕ → Ω → Bool) (ω : Ω) : tau Y ω = 0 ↔ ∀ r, Y r ω = false := by
  classical
  unfold tau
  split_ifs with hex
  · obtain ⟨r, hr⟩ := hex
    constructor
    · intro h; exact h.elim
    · intro h; rw [h r] at hr; exact absurd hr (by simp)
  · simp only [true_iff]
    intro r
    simpa using fun h => hex ⟨r, h⟩

lemma tau_measurable (m : MeasurableSpace Ω) (Y : ℕ → Ω → Bool)
    (hY : ∀ r, Measurable[m] (Y r)) : Measurable[m] (tau Y) := by
  have hs : ∀ r b, MeasurableSet[m] {ω | Y r ω = b} := fun r b =>
    hY r (measurableSet_singleton b)
  let : MeasurableSpace Ω := m
  refine measurable_to_countable' (fun n => ?_)
  cases n with
  | zero =>
    have : tau Y ⁻¹' {0} = ⋂ r, {ω | Y r ω = false} := by
      ext ω; simp [tau_eq_zero]
    rw [this]
    exact MeasurableSet.iInter (fun r => hs r false)
  | succ k =>
    have : tau Y ⁻¹' {k+1} = {ω | Y k ω = true} ∩ ⋂ r, ⋂ (_ : r < k), {ω | Y r ω = false} := by
      ext ω; simp [tau_eq_succ]
    rw [this]
    exact (hs k true).inter (MeasurableSet.iInter (fun r => MeasurableSet.iInter
      (fun _ => hs r false)))

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- the law of `tau` for an i.i.d. Bernoulli(p) sequence -/
lemma tau_law (Y : ℕ → Ω → Bool) (hYm : ∀ r, Measurable (Y r)) (hind : iIndepFun Y P)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlaw : ∀ r, P {ω | Y r ω = true} = ENNReal.ofReal p)
    (m : ℕ) : P {ω | tau Y ω = m + 1} = ENNReal.ofReal ((1 - p) ^ m * p) := by
  have hfalse : ∀ r, P {ω | Y r ω = false} = ENNReal.ofReal (1 - p) := by
    intro r
    have : {ω | Y r ω = false} = {ω | Y r ω = true}ᶜ := by
      ext ω; simp
    have hm : MeasurableSet {ω | Y r ω = true} := hYm r (measurableSet_singleton true)
    rw [this, prob_compl_eq_one_sub hm, hlaw r, ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]
  let t : ℕ → Set Bool := fun r => if r < m then {false} else {true}
  have hset : {ω | tau Y ω = m + 1} = ⋂ r ∈ range (m+1), Y r ⁻¹' t r := by
    ext ω
    simp only [Set.mem_setOf_eq, tau_eq_succ, Set.mem_iInter, mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩ r hr
      by_cases h : r < m
      · simp [t, h, h2 r h]
      · have : r = m := by omega
        subst this; simp [t, h1]
    · intro H
      refine ⟨?_, fun r hr => ?_⟩
      · simpa [t] using H m (by omega)
      · simpa [t, hr] using H r (by omega)
  rw [hset, hind.measure_inter_preimage_eq_mul (range (m+1)) (sets := t)
    (fun _ _ => MeasurableSet.of_discrete), prod_range_succ]
  have h1 : ∀ r ∈ range m, P (Y r ⁻¹' t r) = ENNReal.ofReal (1 - p) := by
    intro r hr
    have : Y r ⁻¹' t r = {ω | Y r ω = false} := by
      ext ω; simp [t, mem_range.mp hr]
    rw [this, hfalse]
  have h2 : Y m ⁻¹' t m = {ω | Y m ω = true} := by
    ext ω; simp [t]
  rw [prod_congr rfl h1, prod_const, card_range, h2, hlaw,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)]

lemma hasSum_geo (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun m : ℕ => (1 - p) ^ m * p) 1 := by
  have h := (hasSum_geometric_of_lt_one (r := 1 - p) (by linarith) (by linarith)).mul_right p
  have e : (1 - (1 - p))⁻¹ * p = 1 := by
    rw [show 1 - (1 - p) = p by ring, inv_mul_cancel₀ hp0.ne']
  rwa [e] at h

lemma hasSum_choose (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    HasSum (fun m : ℕ => ((m + k).choose k : ℝ) * (1 - p) ^ m) (1 / p ^ (k+1)) := by
  have hn : ‖1 - p‖ < 1 := by
    rw [Real.norm_of_nonneg (by linarith)]; linarith
  have h := (summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) k hn).hasSum
  rw [tsum_choose_mul_geometric_of_norm_lt_one k hn] at h
  rwa [show 1 - (1 - p) = p by ring] at h

lemma hasSum_first (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun m : ℕ => ((m:ℝ) + 1) * ((1 - p) ^ m * p)) (1 / p) := by
  have h := (hasSum_choose p hp0 hp1 1).mul_right p
  have e : (1 / p ^ (1+1)) * p = 1 / p := by field_simp
  rw [e] at h
  refine h.congr_fun (fun m => ?_)
  rw [Nat.choose_one_right]; push_cast; ring

lemma hasSum_second (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun m : ℕ => ((m:ℝ) + 1) ^ 2 * ((1 - p) ^ m * p)) ((2 - p) / p ^ 2) := by
  have h := (((hasSum_choose p hp0 hp1 2).mul_left 2).sub (hasSum_choose p hp0 hp1 1)).mul_right p
  have e : (2 * (1 / p ^ (2+1)) - 1 / p ^ (1+1)) * p = (2 - p) / p ^ 2 := by
    field_simp
    ring
  rw [e] at h
  refine h.congr_fun (fun m => ?_)
  have h2 : (((m+2).choose 2 : ℕ) : ℝ) = ((m:ℝ)+2) * ((m:ℝ)+1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  rw [h2, Nat.choose_one_right]; push_cast; ring

/-- integrals of functions of `tau` -/
lemma integral_tau (T : Ω → ℕ) (hT : Measurable T) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hlaw : ∀ m : ℕ, P {ω | T ω = m + 1} = ENNReal.ofReal ((1 - p) ^ m * p))
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (S : ℝ)
    (hS : HasSum (fun m : ℕ => f (m+1) * ((1 - p) ^ m * p)) S) :
    Integrable (fun ω => f (T ω)) P ∧ ∫ ω, f (T ω) ∂P = S := by
  have hq : ∀ m : ℕ, 0 ≤ (1 - p) ^ m * p := fun m =>
    mul_nonneg (pow_nonneg (by linarith) _) hp0.le
  have hmap : ∀ n, (P.map T) {n} = P {ω | T ω = n} := fun n => by
    rw [Measure.map_apply hT (measurableSet_singleton n)]; rfl
  have hprob : IsProbabilityMeasure (P.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  have h0 : (P.map T) {0} = 0 := by
    have htot : ∑' n, (P.map T) {n} = 1 := by
      have := lintegral_countable' (μ := P.map T) (fun _ : ℕ => (1:ℝ≥0∞))
      simpa using this.symm
    rw [tsum_eq_zero_add' ENNReal.summable] at htot
    have : ∑' m : ℕ, (P.map T) {m+1} = 1 := by
      simp only [hmap, hlaw]
      rw [← ENNReal.ofReal_tsum_of_nonneg hq (hasSum_geo p hp0 hp1).summable,
        (hasSum_geo p hp0 hp1).tsum_eq, ENNReal.ofReal_one]
    rw [this] at htot
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by rw [htot, zero_add])
  have hlint : ∫⁻ ω, ENNReal.ofReal (f (T ω)) ∂P = ENNReal.ofReal S := by
    rw [← lintegral_map (f := fun n => ENNReal.ofReal (f n)) (measurable_of_countable _) hT,
      lintegral_countable', tsum_eq_zero_add' ENNReal.summable, h0, mul_zero, zero_add]
    have : ∀ m : ℕ, ENNReal.ofReal (f (m+1)) * (P.map T) {m+1}
        = ENNReal.ofReal (f (m+1) * ((1 - p) ^ m * p)) := fun m => by
      rw [hmap, hlaw, ← ENNReal.ofReal_mul (hf _)]
    rw [tsum_congr this, ← ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (hf _) (hq m)) hS.summable, hS.tsum_eq]
  have hS0 : 0 ≤ S := hS.nonneg (fun m => mul_nonneg (hf _) (hq m))
  have hm : AEStronglyMeasurable (fun ω => f (T ω)) P :=
    ((measurable_of_countable f).comp hT).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[P] fun ω => f (T ω) := Filter.Eventually.of_forall (fun ω => hf _)
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hlint]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hlint, ENNReal.toReal_ofReal hS0]

lemma main {s : ℕ} (hs : 0 < s) (X : Fin s → ℕ → Ω → Bool) (hXm : ∀ i r, Measurable (X i r))
    (hXind : iIndepFun (fun p : Fin s × ℕ => X p.1 p.2) P)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hXlaw : ∀ i r, P {ω | X i r ω = true} = ENNReal.ofReal p)
    (η : ℝ) (hη0 : 0 < η) (hsη : 64 ≤ (s:ℝ) * η ^ 2) :
    (∀ i (m : ℕ), P {ω | tau (X i) ω = m + 1} = ENNReal.ofReal ((1 - p) ^ m * p)) ∧
    (∀ i, ∫ ω, (tau (X i) ω : ℝ) ∂P = 1 / p) ∧
    (∀ i, evariance (fun ω => (tau (X i) ω : ℝ)) P ≤ ENNReal.ofReal ((1 / p) ^ 2)) ∧
    P {ω | η / 2 < |(∑ i, (tau (X i) ω : ℝ)) / (s:ℝ) * p - 1|} ≤ 1 / 16 := by
  have hTm : ∀ i, Measurable (tau (X i)) := fun i => tau_measurable _ _ (hXm i)
  have hrow : ∀ i, iIndepFun (X i) P := fun i =>
    hXind.precomp (g := fun r => (i, r)) (fun a b h => (Prod.mk.inj h).2)
  have hlaw : ∀ i (m : ℕ), P {ω | tau (X i) ω = m + 1} = ENNReal.ofReal ((1 - p) ^ m * p) :=
    fun i m => tau_law (X i) (hXm i) (hrow i) p hp0.le hp1 (hXlaw i) m
  have h1 : ∀ i, Integrable (fun ω => (tau (X i) ω : ℝ)) P ∧
      ∫ ω, (tau (X i) ω : ℝ) ∂P = 1 / p := fun i =>
    integral_tau (tau (X i)) (hTm i) p hp0 hp1 (hlaw i) (fun n => (n:ℝ)) (fun n => by positivity)
      _ (by simpa using hasSum_first p hp0 hp1)
  have h2 : ∀ i, Integrable (fun ω => (tau (X i) ω : ℝ) ^ 2) P ∧
      ∫ ω, (tau (X i) ω : ℝ) ^ 2 ∂P = (2 - p) / p ^ 2 := fun i =>
    integral_tau (tau (X i)) (hTm i) p hp0 hp1 (hlaw i) (fun n => (n:ℝ) ^ 2)
      (fun n => by positivity) _ (by simpa using hasSum_second p hp0 hp1)
  have hLp : ∀ i, MemLp (fun ω => (tau (X i) ω : ℝ)) 2 P := fun i =>
    (memLp_two_iff_integrable_sq (h1 i).1.aestronglyMeasurable).mpr (h2 i).1
  have hvar : ∀ i, variance (fun ω => (tau (X i) ω : ℝ)) P ≤ (1 / p) ^ 2 := by
    intro i
    rw [variance_eq_sub (hLp i)]
    have e : ∫ ω, ((fun ω => (tau (X i) ω : ℝ)) ^ 2) ω ∂P = (2 - p) / p ^ 2 := (h2 i).2
    rw [e, (h1 i).2]
    have : (2 - p) / p ^ 2 - (1 / p) ^ 2 = (1 - p) / p ^ 2 := by field_simp; ring
    rw [this, div_pow, one_pow]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hlaw, fun i => (h1 i).2, fun i => ?_, ?_⟩
  · rw [← (hLp i).ofReal_variance_eq]
    exact ENNReal.ofReal_le_ofReal (hvar i)
  have hpair : Set.Pairwise ((univ : Finset (Fin s)) : Set (Fin s))
      (fun i k => IndepFun (fun ω => (tau (X i) ω : ℝ)) (fun ω => (tau (X k) ω : ℝ)) P) := by
    intro i _ k _ hik
    let mm : Fin s × ℕ → MeasurableSpace Ω := fun q =>
      MeasurableSpace.comap (X q.1 q.2) inferInstance
    have hI : iIndep mm P := hXind
    have hle : ∀ q, mm q ≤ (inferInstance : MeasurableSpace Ω) := fun q => (hXm q.1 q.2).comap_le
    have hd : Disjoint {q : Fin s × ℕ | q.1 = i} {q : Fin s × ℕ | q.1 = k} :=
      Set.disjoint_left.mpr (fun q h h' => hik (h.symm.trans h'))
    have hsup := indep_iSup_of_disjoint hle hI hd
    have hm : ∀ j : Fin s, Measurable[⨆ q ∈ {q : Fin s × ℕ | q.1 = j}, mm q]
        (fun ω => (tau (X j) ω : ℝ)) := by
      intro j
      refine (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (tau_measurable _ _ (fun r => ?_))
      refine Measurable.of_comap_le ?_
      exact le_iSup₂_of_le (j, r) rfl le_rfl
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup (hm i).comap_le)
      (hm k).comap_le
  set Sm : Ω → ℝ := ∑ i, (fun ω => (tau (X i) ω : ℝ)) with hSm
  have hSmLp : MemLp Sm 2 P := memLp_finsetSum' _ (fun i _ => hLp i)
  have hSvar : variance Sm P ≤ s * (1 / p) ^ 2 := by
    rw [hSm, IndepFun.variance_sum (fun i _ => hLp i) hpair]
    refine (sum_le_sum (fun i _ => hvar i)).trans_eq ?_
    simp
  set B : Ω → ℝ := fun ω => (s:ℝ)⁻¹ * Sm ω with hB
  have hBLp : MemLp B 2 P := hSmLp.const_mul _
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hBmean : ∫ ω, B ω ∂P = 1 / p := by
    simp only [hB, hSm, Finset.sum_apply]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (h1 i).1),
      sum_congr rfl (fun i _ => (h1 i).2)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hBvar : variance B P ≤ (s:ℝ)⁻¹ * (1 / p) ^ 2 := by
    rw [hB, variance_const_mul]
    refine (mul_le_mul_of_nonneg_left hSvar (by positivity)).trans_eq ?_
    field_simp
  have hc : 0 < η / (2 * p) := by positivity
  have hsub : {ω | η / 2 < |(∑ i, (tau (X i) ω : ℝ)) / (s:ℝ) * p - 1|}
      ⊆ {ω | η / (2 * p) ≤ |B ω - ∫ x, B x ∂P|} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have e : (∑ i, (tau (X i) ω : ℝ)) / (s:ℝ) * p - 1 = (B ω - 1 / p) * p := by
      simp only [hB, hSm, Finset.sum_apply]; field_simp
    rw [e, abs_mul, abs_of_pos hp0] at hω
    rw [hBmean, div_le_iff₀ (by positivity)]
    nlinarith
  refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hBLp hc).trans ?_)
  have : variance B P / (η / (2 * p)) ^ 2 ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    refine hBvar.trans ?_
    have e1 : (s:ℝ)⁻¹ * (1 / p) ^ 2 = 1 / (s * p ^ 2) := by field_simp
    have e2 : (1:ℝ) / 16 * (η / (2 * p)) ^ 2 = η ^ 2 / (64 * p ^ 2) := by field_simp; ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hsη (sq_nonneg p)
    nlinarith
  refine (ENNReal.ofReal_le_ofReal this).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

lemma final_bounds (η x : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hx : |x - 1| ≤ η / 2) :
    0 < x ∧ Real.exp (-η) ≤ x⁻¹ ∧ x⁻¹ ≤ Real.exp η := by
  rw [abs_le] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hup : x ≤ Real.exp η := by
    have := Real.add_one_le_exp η
    linarith [hx.2]
  have hlo : Real.exp (-η) ≤ x := by
    have h1 : Real.exp (-η) ≤ (1 + η)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp η])
    have h2 : (1 + η)⁻¹ ≤ 1 - η / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith [hx.1]
  refine ⟨hx0, ?_, ?_⟩
  · rw [Real.exp_neg]
    exact inv_anti₀ hx0 hup
  · have := inv_anti₀ (Real.exp_pos _) hlo
    rwa [Real.exp_neg, inv_inv] at this

lemma W0_pos {α : Type} {M : ℕ} [NeZero M] (I : Fin M → Finset α) (lam : ℝ) (hlam : 0 < lam) :
    0 < W0 I lam := by
  unfold W0
  exact sum_pos (fun j _ => pow_pos (by linarith) _) univ_nonempty

lemma unionWeight_pos {α : Type} [DecidableEq α] {M : ℕ} [NeZero M] (I : Fin M → Finset α)
    (lam : ℝ) (hlam : 0 < lam) : 0 < unionWeight I lam := by
  unfold unionWeight
  refine sum_pos (fun J _ => pow_pos hlam _) ⟨∅, ?_⟩
  exact mem_biUnion.mpr ⟨0, mem_univ _, empty_mem_powerset _⟩

end ThreshRankBIS.Dev.L9b

namespace ThreshRankBIS
open ThreshRankBIS.Dev.L9b

theorem chk_lemma_9_counting {α : Type} [DecidableEq α] {M : ℕ} [NeZero M] (I : Fin M → Finset α)
    (lam : ℝ) (hlam : 0 < lam) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin ⌈64 / η ^ 2⌉₊ → ℕ → Ω → Bool) (hXm : ∀ i r, Measurable (X i r))
    (hXind : iIndepFun (fun p : Fin ⌈64 / η ^ 2⌉₊ × ℕ => X p.1 p.2) P)
    (hXlaw : ∀ i r, P {ω | X i r ω = true} =
      ENNReal.ofReal (unionWeight I lam / W0 I lam)) :
    let Z : ℝ := unionWeight I lam
    let W : ℝ := W0 I lam
    let τ : Fin ⌈64 / η ^ 2⌉₊ → Ω → ℕ := fun i ω => by
      classical
      exact if h : ∃ r, X i r ω = true then Nat.find h + 1 else 0
    let τbar : Ω → ℝ := fun ω => (∑ i, (τ i ω : ℝ)) / (⌈64 / η ^ 2⌉₊ : ℝ)
    (∀ i (m : ℕ), P {ω | τ i ω = m + 1} = ENNReal.ofReal ((1 - Z / W) ^ m * (Z / W))) ∧
    (∀ i, ∫ ω, (τ i ω : ℝ) ∂P = W / Z) ∧
    (∀ i, evariance (fun ω => (τ i ω : ℝ)) P ≤ ENNReal.ofReal ((W / Z) ^ 2)) ∧
    P {ω | η / 2 < |τbar ω * Z / W - 1|} ≤ 1 / 16 ∧
    (∀ ω, |τbar ω * Z / W - 1| ≤ η / 2 →
      Real.exp (-η) * Z ≤ W / τbar ω ∧ W / τbar ω ≤ Real.exp η * Z) := by
  intro Z W τ τbar
  have hZ : 0 < Z := unionWeight_pos I lam hlam
  have hW : 0 < W := W0_pos I lam hlam
  have hs : 0 < ⌈64 / η ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hp0 : 0 < Z / W := div_pos hZ hW
  have hp1 : Z / W ≤ 1 := by
    have h : P {ω | X ⟨0, hs⟩ 0 ω = true} ≤ 1 := prob_le_one
    rw [hXlaw, ENNReal.ofReal_le_one] at h
    exact h
  have hsη : 64 ≤ (⌈64 / η ^ 2⌉₊ : ℝ) * η ^ 2 := by
    have h := Nat.le_ceil (64 / η ^ 2)
    rwa [div_le_iff₀ (by positivity)] at h
  have hτ : ∀ i, τ i = tau (X i) := by
    intro i
    funext ω
    simp only [τ, tau]
  have key := main (P := P) hs X hXm hXind (Z / W) hp0 hp1 hXlaw η hη0 hsη
  rw [one_div_div] at key
  have hbar : ∀ ω, τbar ω * Z / W =
      (∑ i, (tau (X i) ω : ℝ)) / (⌈64 / η ^ 2⌉₊ : ℝ) * (Z / W) := by
    intro ω
    simp only [τbar, hτ]
    rw [mul_div_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i m
    simp only [hτ]
    exact key.1 i m
  · intro i
    simp only [hτ]
    exact key.2.1 i
  · intro i
    simp only [hτ]
    exact key.2.2.1 i
  · simp only [hbar]
    exact key.2.2.2
  · intro ω hω
    obtain ⟨hx0, hlo, hhi⟩ := final_bounds η _ hη0 hη1 hω
    have hbpos : 0 < τbar ω := by
      rw [mul_div_assoc] at hx0
      exact pos_of_mul_pos_left hx0 hp0.le
    have e : W / τbar ω = (τbar ω * Z / W)⁻¹ * Z := by
      have h1 := hZ.ne'
      have h2 := hbpos.ne'
      field_simp
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right hlo hZ.le, mul_le_mul_of_nonneg_right hhi hZ.le⟩

end ThreshRankBIS
end

theorem solution : type_of% @ThreshRankBIS.chk_lemma_9_counting := @ThreshRankBIS.chk_lemma_9_counting
