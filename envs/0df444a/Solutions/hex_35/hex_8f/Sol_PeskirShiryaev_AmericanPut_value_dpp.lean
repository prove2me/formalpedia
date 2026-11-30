-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.value_dpp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:06:09.703548+00:00
-- url     : https://prove2.me/submissions/79ce9028-1c96-4804-bf8b-4f62bc183f4a

import Theorems.hex_5a.hex_e3.Thm_PeskirShiryaev_AmericanPut_markov_shift
open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

noncomputable def value_dpp_G (v : ℝ≥0) : MeasurableSpace (ℝ≥0 → ℝ) :=
  ⨆ u ≤ v, MeasurableSpace.comap (fun w : ℝ≥0 → ℝ => w u) (inferInstance : MeasurableSpace ℝ)

lemma value_dpp_G_mono {u v : ℝ≥0} (huv : u ≤ v) : value_dpp_G u ≤ value_dpp_G v :=
  biSup_mono fun _ h => le_trans h huv

lemma value_dpp_G_le (v : ℝ≥0) :
    value_dpp_G v ≤ (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)) :=
  iSup₂_le fun u _ => (measurable_pi_apply u).comap_le

lemma value_dpp_comap_B {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (v : ℝ≥0) :
    MeasurableSpace.comap (fun ω u => M.B u ω) (value_dpp_G v) = M.filtration v := by
  simp only [value_dpp_G, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

lemma value_dpp_comap_W {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (h v : ℝ≥0) :
    MeasurableSpace.comap (fun ω u => M.B (h + u) ω - M.B h ω) (value_dpp_G v)
      ≤ M.filtration (h + v) := by
  simp only [value_dpp_G, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun u hu => ?_
  have hA : StronglyAdapted M.filtration M.B := Filtration.stronglyAdapted_natural M.measurable
  have h1 : Measurable[M.filtration (h + v)] (M.B (h + u)) :=
    ((hA (h + u)).mono (M.filtration.mono (add_le_add le_rfl hu))).measurable
  have h2 : Measurable[M.filtration (h + v)] (M.B h) :=
    ((hA h).mono (M.filtration.mono le_self_add)).measurable
  exact (h1.sub h2).comap_le

lemma value_dpp_DD {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime M.filtration (fun ω => (τ ω : WithTop ℝ≥0))) (s : ℝ≥0) :
    ∃ D : Set (ℝ≥0 → ℝ), MeasurableSet[value_dpp_G s] D ∧
      (fun ω u => M.B u ω) ⁻¹' D = {ω | τ ω ≤ s} := by
  have h1 := hτ s
  have : {ω | ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = {ω | τ ω ≤ s} := by
    ext ω; exact WithTop.coe_le_coe
  rw [this, ← value_dpp_comap_B M s] at h1
  exact h1

lemma value_dpp_stopping_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime M.filtration (fun ω => (τ ω : WithTop ℝ≥0))) : Measurable τ := by
  refine measurable_of_Iic fun s => ?_
  have h1 := M.filtration.le s _ (hτ s)
  have : {ω | ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = τ ⁻¹' Set.Iic s := by
    ext ω; exact WithTop.coe_le_coe
  rwa [this] at h1

lemma value_dpp_Bmeas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    Measurable (fun ω u => M.B u ω) :=
  measurable_pi_lambda _ fun u => (M.measurable u).measurable

noncomputable def value_dpp_d (H : ℝ≥0) (n j : ℕ) : ℝ≥0 := min H ((j : ℝ≥0) / 2 ^ n)

lemma value_dpp_d_mono (H : ℝ≥0) (n : ℕ) : Monotone (value_dpp_d H n) := by
  intro i j hij
  unfold value_dpp_d
  gcongr

lemma value_dpp_d_top (H : ℝ≥0) (n j : ℕ) (hj : ⌈H * 2 ^ n⌉₊ ≤ j) : value_dpp_d H n j = H := by
  unfold value_dpp_d
  refine min_eq_left ?_
  rw [le_div_iff₀ (pow_pos (by norm_num) n)]
  exact (Nat.le_ceil _).trans (by exact_mod_cast hj)

open Classical in
noncomputable def value_dpp_J (D : ℕ → Set (ℝ≥0 → ℝ)) (N : ℕ) (w : ℝ≥0 → ℝ) : ℕ :=
  Nat.find (⟨N, Or.inr le_rfl⟩ : ∃ j, w ∈ D j ∨ N ≤ j)

open Classical in
lemma value_dpp_J_spec (D : ℕ → Set (ℝ≥0 → ℝ)) (N : ℕ) (w : ℝ≥0 → ℝ) :
    (w ∈ D (value_dpp_J D N w) ∨ N ≤ value_dpp_J D N w) ∧
      ∀ i < value_dpp_J D N w, ¬ (w ∈ D i ∨ N ≤ i) := by
  unfold value_dpp_J
  exact ⟨Nat.find_spec (p := fun j => w ∈ D j ∨ N ≤ j) _, fun i hi => Nat.find_min _ hi⟩

open Classical in
lemma value_dpp_J_eq (D : ℕ → Set (ℝ≥0 → ℝ)) (N j : ℕ) :
    {w | value_dpp_J D N w = j} =
      (D j ∪ {_w | N ≤ j}) ∩ ⋂ i ∈ Finset.range j, (D i ∪ {_w | N ≤ i})ᶜ := by
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter,
    Finset.mem_range, Set.mem_compl_iff]
  unfold value_dpp_J
  rw [Nat.find_eq_iff]

lemma value_dpp_J_meas (D : ℕ → Set (ℝ≥0 → ℝ)) (N : ℕ) (H : ℝ≥0) (n : ℕ)
    (hD : ∀ j, MeasurableSet[value_dpp_G (value_dpp_d H n j)] (D j)) (j : ℕ) :
    MeasurableSet[value_dpp_G (value_dpp_d H n j)] {w | value_dpp_J D N w = j} := by
  rw [value_dpp_J_eq]
  refine MeasurableSet.inter ((hD j).union (MeasurableSet.const _)) ?_
  refine Finset.measurableSet_biInter _ fun i hi => ?_
  have hij : i ≤ j := (Finset.mem_range.mp hi).le
  exact (value_dpp_G_mono (value_dpp_d_mono H n hij) _
    ((hD i).union (MeasurableSet.const _))).compl

def value_dpp_Good (H : ℝ≥0) (g : (ℝ≥0 → ℝ) → ℝ≥0) : Prop :=
  (∀ v, MeasurableSet[value_dpp_G v] {w | g w ≤ v}) ∧ (∀ w, g w ≤ H) ∧
    Measurable g ∧ Measurable (fun w : ℝ≥0 → ℝ => w (g w))

lemma value_dpp_dyadic {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (H : ℝ≥0) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime M.filtration (fun ω => (τ ω : WithTop ℝ≥0))) (hτH : ∀ ω, τ ω ≤ H)
    (n : ℕ) :
    ∃ g, value_dpp_Good H g ∧ ∀ ω, τ ω ≤ g (fun u => M.B u ω) ∧
      (g (fun u => M.B u ω) : ℝ) ≤ τ ω + (1 / 2 : ℝ) ^ n := by
  choose D hD hpre using fun j => value_dpp_DD M τ hτ (value_dpp_d H n j)
  set N := ⌈H * 2 ^ n⌉₊ with hN
  have hJm : ∀ j, MeasurableSet[value_dpp_G (value_dpp_d H n j)] {w | value_dpp_J D N w = j} :=
    value_dpp_J_meas D N H n hD
  have hJmeas : Measurable (value_dpp_J D N) :=
    measurable_to_countable' fun j => value_dpp_G_le _ _ (hJm j)
  refine ⟨fun w => value_dpp_d H n (value_dpp_J D N w), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    have : {w | value_dpp_d H n (value_dpp_J D N w) ≤ v} =
        ⋃ j, {w | value_dpp_J D N w = j} ∩ {_w | value_dpp_d H n j ≤ v} := by
      ext w; simp
    rw [this]
    refine MeasurableSet.iUnion fun j => ?_
    by_cases hj : value_dpp_d H n j ≤ v
    · simp only [hj, Set.setOf_true, Set.inter_univ]
      exact value_dpp_G_mono hj _ (hJm j)
    · simp [hj]
  · intro w; exact min_le_left _ _
  · exact (measurable_of_countable (value_dpp_d H n)).comp hJmeas
  · have h1 : Measurable (fun p : (ℝ≥0 → ℝ) × ℕ => p.1 (value_dpp_d H n p.2)) :=
      measurable_from_prod_countable_left fun j => measurable_pi_apply (value_dpp_d H n j)
    exact h1.comp (measurable_id.prodMk hJmeas)
  · intro ω
    have hiff : ∀ j, ((fun u => M.B u ω) ∈ D j ∨ N ≤ j) ↔ τ ω ≤ value_dpp_d H n j := by
      intro j
      have h1 : (fun u => M.B u ω) ∈ D j ↔ τ ω ≤ value_dpp_d H n j := by
        have := congrArg (fun S => ω ∈ S) (hpre j)
        simpa using this
      constructor
      · rintro (h | h)
        · exact h1.mp h
        · rw [value_dpp_d_top H n j h]; exact hτH ω
      · intro h; exact Or.inl (h1.mpr h)
    obtain ⟨hs, hmin⟩ := value_dpp_J_spec D N (fun u => M.B u ω)
    refine ⟨(hiff _).mp hs, ?_⟩
    show (value_dpp_d H n (value_dpp_J D N (fun u => M.B u ω)) : ℝ) ≤ τ ω + (1 / 2 : ℝ) ^ n
    rcases hJ : value_dpp_J D N (fun u => M.B u ω) with _ | i
    · simp [value_dpp_d]
      positivity
    · have hlt := hmin i (by rw [hJ]; exact Nat.lt_succ_self i)
      rw [hiff] at hlt
      have hlt' : value_dpp_d H n i < τ ω := lt_of_not_ge hlt
      have hi : ((i : ℝ≥0) / 2 ^ n) < τ ω := by
        unfold value_dpp_d at hlt'
        rcases min_lt_iff.mp hlt' with h | h
        · exact absurd (hτH ω) (not_le.mpr h)
        · exact h
      have hi' : ((i : ℝ) / 2 ^ n) < (τ ω : ℝ) := by exact_mod_cast hi
      have hup : (value_dpp_d H n (i + 1) : ℝ) ≤ ((i : ℝ) + 1) / 2 ^ n := by
        have : value_dpp_d H n (i + 1) ≤ ((i + 1 : ℕ) : ℝ≥0) / 2 ^ n := min_le_right _ _
        have := (NNReal.coe_le_coe.mpr this)
        simpa using this
      have : ((i : ℝ) + 1) / 2 ^ n = (i : ℝ) / 2 ^ n + (1 / 2 : ℝ) ^ n := by
        rw [add_div, one_div_pow]
      linarith

lemma value_dpp_pt_bound' {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (y : ℝ) (hy : 0 ≤ y)
    (s : ℝ≥0) (z : ℝ) :
    0 ≤ Real.exp (-M.r * s) * M.payoff (y * Real.exp z) ∧
      Real.exp (-M.r * s) * M.payoff (y * Real.exp z) ≤ M.K := by
  have hS : 0 ≤ y * Real.exp z := by positivity
  have hp0 : 0 ≤ M.payoff (y * Real.exp z) := le_max_right _ _
  have hpK : M.payoff (y * Real.exp z) ≤ M.K := max_le (by linarith) M.K_pos.le
  have he : Real.exp (-M.r * s) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]; exact neg_nonpos.mpr (mul_nonneg M.r_pos.le s.2)
  exact ⟨by positivity, (mul_le_of_le_one_left hp0 he).trans hpK⟩

lemma value_dpp_pt_bound {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (y : ℝ) (hy : 0 ≤ y)
    (s : ℝ≥0) (ω : Ω) :
    0 ≤ Real.exp (-M.r * s) * M.payoff (M.stock y s ω) ∧
      Real.exp (-M.r * s) * M.payoff (M.stock y s ω) ≤ M.K :=
  value_dpp_pt_bound' M y hy s _

lemma value_dpp_cont {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (y : ℝ) (ω : Ω) :
    Continuous (fun s : ℝ≥0 => Real.exp (-M.r * (s : ℝ)) * M.payoff (M.stock y s ω)) := by
  have hB := M.continuous ω
  unfold Model.payoff Model.stock
  fun_prop

lemma value_dpp_joint {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (y : ℝ) :
    Measurable (fun p : ℝ≥0 × Ω =>
      Real.exp (-M.r * (p.1 : ℝ)) * M.payoff (M.stock y p.1 p.2)) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (s : ℝ≥0) (ω : Ω) => Real.exp (-M.r * (s : ℝ)) * M.payoff (M.stock y s ω)) ?_ ?_
  · intro ω
    exact value_dpp_cont M y ω
  · intro s
    have hB := (M.measurable s).measurable
    unfold Model.payoff Model.stock
    fun_prop

lemma value_dpp_integrable {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (y : ℝ) (hy : 0 ≤ y)
    (σ : Ω → ℝ≥0) (hσ : Measurable σ) :
    Integrable (fun ω => Real.exp (-M.r * (σ ω : ℝ)) * M.payoff (M.stock y (σ ω) ω)) M.P := by
  have := M.probability
  refine Integrable.of_bound ?_ M.K ?_
  · exact ((value_dpp_joint M y).comp (hσ.prodMk measurable_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    obtain ⟨h0, h1⟩ := value_dpp_pt_bound M y hy (σ ω) ω
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1

lemma value_dpp_reward_le {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (y : ℝ) (hy : 0 ≤ y)
    (σ : Ω → ℝ≥0) : M.reward y σ ≤ M.K := by
  have := M.probability
  have h := norm_integral_le_of_norm_le_const (μ := M.P) (C := M.K)
    (f := fun ω => Real.exp (-M.r * (σ ω : ℝ)) * M.payoff (M.stock y (σ ω) ω))
    (Filter.Eventually.of_forall fun ω => by
      obtain ⟨h0, h1⟩ := value_dpp_pt_bound M y hy (σ ω) ω
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have h1 : M.P.real Set.univ = 1 := by simp
  rw [h1, mul_one] at h
  exact (Real.le_norm_self _).trans h

lemma value_dpp_reward_nonneg {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (y : ℝ)
    (hy : 0 ≤ y) (σ : Ω → ℝ≥0) : 0 ≤ M.reward y σ :=
  integral_nonneg fun ω => (value_dpp_pt_bound M y hy (σ ω) ω).1

lemma value_dpp_bdd {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t y : ℝ) (hy : 0 ≤ y) :
    BddAbove {v | ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ v = M.reward y τ} :=
  ⟨M.K, by rintro v ⟨τ, -, rfl⟩; exact value_dpp_reward_le M y hy τ⟩

lemma value_dpp_adm_zero {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t : ℝ) :
    M.Admissible t (fun _ => 0) :=
  ⟨isStoppingTime_const _ (0 : ℝ≥0), fun _ => bot_le⟩

lemma value_dpp_nonempty {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t y : ℝ) :
    {v | ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ v = M.reward y τ}.Nonempty :=
  ⟨_, fun _ => 0, value_dpp_adm_zero M t, rfl⟩

lemma value_dpp_le_value {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t y : ℝ) (hy : 0 ≤ y)
    (τ : Ω → ℝ≥0) (hτ : M.Admissible t τ) : M.reward y τ ≤ M.value t y :=
  le_csSup (value_dpp_bdd M t y hy) ⟨τ, hτ, rfl⟩

lemma value_dpp_value_nonneg {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t y : ℝ)
    (hy : 0 ≤ y) : 0 ≤ M.value t y :=
  (value_dpp_reward_nonneg M y hy _).trans (value_dpp_le_value M t y hy _ (value_dpp_adm_zero M t))

lemma value_dpp_near {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t y : ℝ) (ε : ℝ)
    (hε : 0 < ε) : ∃ τ, M.Admissible t τ ∧ M.value t y - ε < M.reward y τ := by
  have h : M.value t y - ε < sSup {v | ∃ τ : Ω → ℝ≥0, M.Admissible t τ ∧ v = M.reward y τ} := by
    show M.value t y - ε < M.value t y; linarith
  obtain ⟨v, ⟨τ, hτ, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (value_dpp_nonempty M t y) h
  exact ⟨τ, hτ, hv⟩

lemma value_dpp_approx {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (H : ℝ≥0) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime M.filtration (fun ω => (τ ω : WithTop ℝ≥0))) (hτH : ∀ ω, τ ω ≤ H)
    (y : ℝ) (hy : 0 ≤ y) (ε : ℝ) (hε : 0 < ε) :
    ∃ g, value_dpp_Good H g ∧ M.reward y τ - ε < M.reward y (fun ω => g (fun u => M.B u ω)) := by
  have := M.probability
  choose g hg hclose using value_dpp_dyadic M H τ hτ hτH
  have hlim : Filter.Tendsto (fun n => M.reward y (fun ω => g n (fun u => M.B u ω)))
      Filter.atTop (nhds (M.reward y τ)) := by
    unfold Model.reward
    refine tendsto_integral_of_dominated_convergence (fun _ => M.K) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact ((value_dpp_joint M y).comp
        (((hg n).2.2.1.comp (value_dpp_Bmeas M)).prodMk measurable_id)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun ω => ?_
      obtain ⟨h0, h1⟩ := value_dpp_pt_bound M y hy (g n (fun u => M.B u ω)) ω
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    · refine Filter.Eventually.of_forall fun ω => ?_
      have hc := (value_dpp_cont M y ω).tendsto (τ ω)
      refine hc.comp ?_
      rw [← NNReal.tendsto_coe]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n => NNReal.coe_le_coe.mpr (hclose n ω).1) (fun n => (hclose n ω).2)
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num)).const_add (τ ω : ℝ)
      simpa using this
  obtain ⟨n, hn⟩ := (hlim.eventually
    (lt_mem_nhds (show M.reward y τ - ε < M.reward y τ by linarith))).exists
  exact ⟨g n, hg n, hn⟩

lemma value_dpp_payoff_cmp {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (a b c z e : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c * a) (hz : 0 < z) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    e * M.payoff (a * z) ≤ e * M.payoff (b * z) + (c - 1) * M.K := by
  have hK := M.K_pos
  have hc : 1 ≤ c := by
    by_contra hc
    push Not at hc
    nlinarith
  have key : M.payoff (a * z) ≤ M.payoff (b * z) + (c - 1) * M.K := by
    unfold Model.payoff
    rcases le_total M.K (a * z) with h | h
    · rw [max_eq_right (by linarith)]
      have := le_max_right (M.K - b * z) 0
      nlinarith
    · rw [max_eq_left (by linarith)]
      have h2 := le_max_left (M.K - b * z) 0
      have h3 := mul_le_mul_of_nonneg_right hbc hz.le
      have h4 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hc)
      nlinarith
  have hp0 : 0 ≤ M.payoff (b * z) := le_max_right _ _
  have hcK : 0 ≤ (c - 1) * M.K := mul_nonneg (sub_nonneg.2 hc) hK.le
  nlinarith

lemma value_dpp_reward_anti {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (σ : Ω → ℝ≥0) (hσ : Measurable σ) :
    M.reward b σ ≤ M.reward a σ := by
  unfold Model.reward
  refine integral_mono (value_dpp_integrable M b (ha.trans hab) σ hσ)
    (value_dpp_integrable M a ha σ hσ) fun ω => ?_
  have he : 0 ≤ Real.exp (-M.r * (σ ω : ℝ)) := (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left ?_ he
  unfold Model.payoff Model.stock
  refine max_le_max ?_ le_rfl
  have := Real.exp_pos (M.sigma * M.B (σ ω) ω + (M.r - M.sigma ^ 2 / 2) * (σ ω : ℝ))
  nlinarith

lemma value_dpp_value_cmp {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t a b c : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c * a) :
    M.value t a ≤ M.value t b + (c - 1) * M.K := by
  have := M.probability
  refine csSup_le (value_dpp_nonempty M t a) ?_
  rintro v ⟨τ, hτ, rfl⟩
  have hm := value_dpp_stopping_meas M τ hτ.1
  have hb : 0 ≤ b := by linarith
  have h1 : M.reward a τ ≤ M.reward b τ + (c - 1) * M.K := by
    have hi := integral_mono (value_dpp_integrable M a ha.le τ hm)
      ((value_dpp_integrable M b hb τ hm).add (integrable_const ((c - 1) * M.K))) (fun ω => by
        simp only [Pi.add_apply]
        exact value_dpp_payoff_cmp M a b c _ _ ha hab hbc (Real.exp_pos _) (Real.exp_pos _).le
          (by rw [Real.exp_le_one_iff, neg_mul]
              exact neg_nonpos.mpr (mul_nonneg M.r_pos.le (τ ω).2)))
    simp only [Pi.add_apply] at hi
    rw [integral_add (value_dpp_integrable M b hb τ hm) (integrable_const _)] at hi
    simpa [Model.reward] using hi
  have h2 := value_dpp_le_value M t b hb τ hτ
  linarith

lemma value_dpp_splice {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t x : ℝ)
    (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) (h : ℝ≥0) (hh : (h : ℝ) ≤ M.T - t)
    (g : ℤ → (ℝ≥0 → ℝ) → ℝ≥0) (hg : ∀ k, value_dpp_Good (M.T - (t + h)).toNNReal (g k))
    (κ : ℝ → ℤ) (hκ : Measurable κ) :
    Integrable (fun ω => Real.exp (-M.r * h) *
      M.reward (M.stock x h ω) (fun ω' => g (κ (M.stock x h ω)) (fun u => M.B u ω'))) M.P ∧
    ∫ ω, Real.exp (-M.r * h) *
      M.reward (M.stock x h ω) (fun ω' => g (κ (M.stock x h ω)) (fun u => M.B u ω')) ∂M.P
      ≤ M.value t x := by
  have := M.probability
  let F : (ℝ × (ℝ≥0 → ℝ)) × ℤ → ℝ := fun q => Real.exp (-M.r * h) *
    (Real.exp (-M.r * (g q.2 q.1.2 : ℝ)) * M.payoff (max q.1.1 0 *
      Real.exp (M.sigma * q.1.2 (g q.2 q.1.2) + (M.r - M.sigma ^ 2 / 2) * (g q.2 q.1.2 : ℝ))))
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    have h1 : Measurable fun p : ℝ × (ℝ≥0 → ℝ) => (g k p.2 : ℝ) :=
      measurable_coe_nnreal_real.comp ((hg k).2.2.1.comp measurable_snd)
    have h2 : Measurable fun p : ℝ × (ℝ≥0 → ℝ) => p.2 (g k p.2) :=
      (hg k).2.2.2.comp measurable_snd
    simp only [F, Model.payoff]
    fun_prop
  let Φ : ℝ × (ℝ≥0 → ℝ) → ℝ := fun p => F (p, κ p.1)
  have hΦ : Measurable Φ := hF.comp (measurable_id.prodMk (hκ.comp measurable_fst))
  have he0 : 0 < Real.exp (-M.r * h) := Real.exp_pos _
  have he1 : Real.exp (-M.r * h) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]; exact neg_nonpos.mpr (mul_nonneg M.r_pos.le h.2)
  have hΦC : ∀ p, |Φ p| ≤ M.K := by
    intro p
    obtain ⟨h0, h1⟩ := value_dpp_pt_bound' M (max p.1 0) (le_max_right _ _) (g (κ p.1) p.2)
      (M.sigma * p.2 (g (κ p.1) p.2) + (M.r - M.sigma ^ 2 / 2) * (g (κ p.1) p.2 : ℝ))
    show |Real.exp (-M.r * h) * _| ≤ M.K
    rw [abs_of_nonneg (mul_nonneg he0.le h0)]
    exact (mul_le_of_le_one_left h0 he1).trans h1
  have hBh : Measurable[M.filtration h] (M.B h) :=
    ((Filtration.stronglyAdapted_natural M.measurable) h).measurable
  have hY : Measurable[M.filtration h] (fun ω => M.stock x h ω) := by
    unfold Model.stock
    exact measurable_const.mul (Real.measurable_exp.comp ((hBh.const_mul _).add_const _))
  have hms := markov_shift M h Φ hΦ M.K hΦC (fun ω => M.stock x h ω) hY Set.univ
    MeasurableSet.univ
  simp only [Measure.restrict_univ] at hms
  have hinner : ∀ ω, Real.exp (-M.r * h) *
      M.reward (M.stock x h ω) (fun ω' => g (κ (M.stock x h ω)) (fun u => M.B u ω')) =
      ∫ ω', Φ (M.stock x h ω, fun u => M.B u ω') ∂M.P := by
    intro ω
    have hpos : 0 < M.stock x h ω := by unfold Model.stock; positivity
    generalize M.stock x h ω = y at hpos ⊢
    simp only [Φ, F]
    rw [max_eq_left hpos.le, integral_const_mul]
    rfl
  have hInnerMeas : StronglyMeasurable (fun y => ∫ ω', Φ (y, fun u => M.B u ω') ∂M.P) := by
    refine StronglyMeasurable.integral_prod_right (f := fun y ω' => Φ (y, fun u => M.B u ω')) ?_
    exact (hΦ.comp (measurable_fst.prodMk
      ((value_dpp_Bmeas M).comp measurable_snd))).stronglyMeasurable
  have hXmeas : Measurable (fun ω => M.stock x h ω) := hY.mono (M.filtration.le h) le_rfl
  have hint : Integrable (fun ω => ∫ ω', Φ (M.stock x h ω, fun u => M.B u ω') ∂M.P) M.P := by
    refine Integrable.of_bound (hInnerMeas.measurable.comp hXmeas).aestronglyMeasurable M.K ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    have := norm_integral_le_of_norm_le_const (μ := M.P)
      (f := fun ω' => Φ (M.stock x h ω, fun u => M.B u ω')) (C := M.K)
      (Filter.Eventually.of_forall fun ω' => by rw [Real.norm_eq_abs]; exact hΦC _)
    have h1 : M.P.real Set.univ = 1 := by simp
    rwa [h1, mul_one] at this
  refine ⟨?_, ?_⟩
  · simp_rw [hinner]; exact hint
  · simp_rw [hinner]
    rw [← hms]
    let ρ : Ω → ℝ≥0 := fun ω => h + g (κ (M.stock x h ω)) (fun u => M.B (h + u) ω - M.B h ω)
    have hρ : M.Admissible t ρ := by
      refine ⟨fun i => ?_, fun ω => ?_⟩
      · have hset : {ω | ((ρ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} = {ω | ρ ω ≤ i} := by
          ext ω; exact WithTop.coe_le_coe
        show MeasurableSet[M.filtration i] {ω | ((ρ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)}
        rw [hset]
        by_cases hhi : h ≤ i
        · obtain ⟨v, rfl⟩ : ∃ v, i = h + v := ⟨i - h, (add_tsub_cancel_of_le hhi).symm⟩
          have : {ω | ρ ω ≤ h + v} = ⋃ k : ℤ, {ω | κ (M.stock x h ω) = k} ∩
              (fun ω u => M.B (h + u) ω - M.B h ω) ⁻¹' {w | g k w ≤ v} := by
            ext ω
            simp only [ρ, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
              add_le_add_iff_left]
            constructor
            · intro hle; exact ⟨_, rfl, hle⟩
            · rintro ⟨k, hk, hle⟩; rw [hk]; exact hle
          rw [this]
          refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
          · have h1 : MeasurableSet[M.filtration h] {ω | κ (M.stock x h ω) = k} :=
              (hκ.comp hY) (measurableSet_singleton k)
            exact M.filtration.mono le_self_add _ h1
          · exact value_dpp_comap_W M h v _ ⟨_, (hg k).1 v, rfl⟩
        · have : {ω | ρ ω ≤ i} = ∅ := by
            ext ω
            simp only [ρ, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
            exact lt_of_lt_of_le (lt_of_not_ge hhi) le_self_add
          rw [this]; exact @MeasurableSet.empty _ (M.filtration i)
      · have h1 := (hg (κ (M.stock x h ω))).2.1 (fun u => M.B (h + u) ω - M.B h ω)
        show h + _ ≤ _
        rw [← NNReal.coe_le_coe] at h1 ⊢
        push_cast
        rw [Real.coe_toNNReal _ (by linarith [ht.2])]
        rw [Real.coe_toNNReal _ (by linarith)] at h1
        linarith
    have hid : ∀ ω, Φ (M.stock x h ω, fun u => M.B (h + u) ω - M.B h ω) =
        Real.exp (-M.r * (ρ ω : ℝ)) * M.payoff (M.stock x (ρ ω) ω) := by
      intro ω
      have hpos : 0 < M.stock x h ω := by unfold Model.stock; positivity
      simp only [Φ, F, ρ]
      rw [max_eq_left hpos.le]
      generalize g (κ (M.stock x h ω)) (fun u => M.B (h + u) ω - M.B h ω) = s
      simp only [Model.stock, NNReal.coe_add]
      have e1 : Real.exp (-M.r * ((h : ℝ) + s)) = Real.exp (-M.r * h) * Real.exp (-M.r * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : x * Real.exp (M.sigma * M.B h ω + (M.r - M.sigma ^ 2 / 2) * h) *
          Real.exp (M.sigma * (M.B (h + s) ω - M.B h ω) + (M.r - M.sigma ^ 2 / 2) * s) =
          x * Real.exp (M.sigma * M.B (h + s) ω + (M.r - M.sigma ^ 2 / 2) * ((h : ℝ) + s)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [e1, e2]; ring
    calc ∫ ω, Φ (M.stock x h ω, fun u => M.B (h + u) ω - M.B h ω) ∂M.P = M.reward x ρ := by
          unfold Model.reward; exact integral_congr_ae (Filter.Eventually.of_forall hid)
      _ ≤ M.value t x := value_dpp_le_value M t x hx.le ρ hρ

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (t x : ℝ)
    (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) (h : ℝ≥0) (hh : (h : ℝ) ≤ M.T - t) :
    ∫ ω, Real.exp (-M.r * h) * M.value (t + h) (M.stock x h ω) ∂M.P ≤ M.value t x := by
  have := M.probability
  have hK := M.K_pos
  suffices hs : ∀ ε : ℝ, 0 < ε →
      ∫ ω, Real.exp (-M.r * h) * M.value (t + h) (M.stock x h ω) ∂M.P ≤ M.value t x + 3 * ε by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hs (ε / 3) (by positivity)
    linarith
  intro ε hε
  set H : ℝ≥0 := (M.T - (t + h)).toNNReal with hH
  set L : ℝ := Real.log (1 + ε / M.K) with hL
  have hεK : 0 < ε / M.K := div_pos hε hK
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have heL : Real.exp L = 1 + ε / M.K := Real.exp_log (by linarith)
  have hcK : (Real.exp L - 1) * M.K = ε := by rw [heL]; field_simp; ring
  have hchoice : ∀ k : ℤ, ∃ g, value_dpp_Good H g ∧
      M.value (t + h) (Real.exp (k * L)) - 2 * ε <
        M.reward (Real.exp (k * L)) (fun ω => g (fun u => M.B u ω)) := by
    intro k
    obtain ⟨τ, hτ, hτv⟩ := value_dpp_near M (t + h) (Real.exp (k * L)) ε hε
    obtain ⟨g, hg, hgv⟩ := value_dpp_approx M H τ hτ.1 hτ.2 (Real.exp (k * L))
      (Real.exp_pos _).le ε hε
    exact ⟨g, hg, by linarith⟩
  choose g hg hgv using hchoice
  have hκ : Measurable (fun y : ℝ => ⌈Real.log y / L⌉) :=
    Int.measurable_ceil.comp (Real.measurable_log.div_const L)
  obtain ⟨hint, hle⟩ := value_dpp_splice M t x ht hx h hh g hg _ hκ
  have hpt : ∀ ω, Real.exp (-M.r * h) * M.value (t + h) (M.stock x h ω) ≤
      Real.exp (-M.r * h) * M.reward (M.stock x h ω)
        (fun ω' => g ⌈Real.log (M.stock x h ω) / L⌉ (fun u => M.B u ω')) + 3 * ε := by
    intro ω
    have hypos : 0 < M.stock x h ω := by unfold Model.stock; positivity
    generalize M.stock x h ω = y at hypos ⊢
    set k : ℤ := ⌈Real.log y / L⌉ with hk
    have hk1 : y ≤ Real.exp (k * L) := by
      have h1 : Real.log y / L ≤ k := Int.le_ceil _
      have h2 : Real.log y ≤ k * L := (div_le_iff₀ hL0).mp h1
      calc y = Real.exp (Real.log y) := (Real.exp_log hypos).symm
        _ ≤ Real.exp (k * L) := Real.exp_le_exp.mpr h2
    have hk2 : Real.exp (k * L) ≤ Real.exp L * y := by
      have h1 : (k : ℝ) < Real.log y / L + 1 := Int.ceil_lt_add_one _
      have h2 : ((k : ℝ) - 1) * L < Real.log y := by
        have : (k : ℝ) - 1 < Real.log y / L := by linarith
        exact (lt_div_iff₀ hL0).mp this
      calc Real.exp (k * L) ≤ Real.exp (L + Real.log y) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp L * y := by rw [Real.exp_add, Real.exp_log hypos]
    have hσm : Measurable (fun ω' => g k (fun u => M.B u ω')) :=
      (hg k).2.2.1.comp (value_dpp_Bmeas M)
    have hmono := value_dpp_reward_anti M y (Real.exp (k * L)) hypos.le hk1 _ hσm
    have hcmp := value_dpp_value_cmp M (t + h) y (Real.exp (k * L)) (Real.exp L) hypos hk1 hk2
    have hgk := hgv k
    have he0 : 0 < Real.exp (-M.r * h) := Real.exp_pos _
    have he1 : Real.exp (-M.r * h) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]; exact neg_nonpos.mpr (mul_nonneg M.r_pos.le h.2)
    have hV : M.value (t + h) y ≤ M.reward y (fun ω' => g k (fun u => M.B u ω')) + 3 * ε := by
      linarith
    nlinarith
  calc ∫ ω, Real.exp (-M.r * h) * M.value (t + h) (M.stock x h ω) ∂M.P
      ≤ ∫ ω, (Real.exp (-M.r * h) * M.reward (M.stock x h ω)
          (fun ω' => g ⌈Real.log (M.stock x h ω) / L⌉ (fun u => M.B u ω')) + 3 * ε) ∂M.P := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
          (hint.add (integrable_const _)) (Filter.Eventually.of_forall hpt)
        have hypos : 0 < M.stock x h ω := by unfold Model.stock; positivity
        exact mul_nonneg (Real.exp_pos _).le (value_dpp_value_nonneg M _ _ hypos.le)
    _ = ∫ ω, Real.exp (-M.r * h) * M.reward (M.stock x h ω)
          (fun ω' => g ⌈Real.log (M.stock x h ω) / L⌉ (fun u => M.B u ω')) ∂M.P + 3 * ε := by
        rw [integral_add hint (integrable_const _)]; simp
    _ ≤ M.value t x + 3 * ε := by linarith
