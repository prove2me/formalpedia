-- Prove2me | solution 1 for CorreaThreshold.Adaptive.quantile_le_dp
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T14:53:20.647965+00:00
-- url     : https://prove2.me/submissions/d51a0f3e-2d6d-494d-8225-e9c84cbd2254

import Mathlib
import Definitions.hex_d5.hex_0b.Def_CorreaThreshold_Adaptive_Setting

open CorreaThreshold.Adaptive MeasureTheory ProbabilityTheory

open Classical in
private lemma qldp_firstReward_succ {k : ℕ} (stop : Fin (k + 1) → Prop) (x : Fin (k + 1) → ℝ) :
    firstReward stop x =
      if stop 0 then x 0 else firstReward (fun j => stop j.succ) (Fin.tail x) := by
  classical
  unfold firstReward
  by_cases h0 : stop 0
  · have hne : (Finset.univ.filter stop).Nonempty := ⟨0, by simp [h0]⟩
    rw [dif_pos hne, if_pos h0]
    congr 1
    exact le_antisymm (Finset.min'_le _ _ (by simp [h0])) (Fin.zero_le _)
  · rw [if_neg h0]
    have hS : Finset.univ.filter stop =
        (Finset.univ.filter (fun j : Fin k => stop j.succ)).map (Fin.succEmb k) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h0]
      · simp
    by_cases hT : (Finset.univ.filter (fun j : Fin k => stop j.succ)).Nonempty
    · have hne : (Finset.univ.filter stop).Nonempty := by
        rw [hS]; exact hT.map
      rw [dif_pos hne, dif_pos hT]
      have hmin : (Finset.univ.filter stop).min' hne =
          ((Finset.univ.filter (fun j : Fin k => stop j.succ)).min' hT).succ := by
        apply le_antisymm
        · apply Finset.min'_le
          rw [hS]
          exact Finset.mem_map_of_mem _ (Finset.min'_mem _ hT)
        · have hm : (Finset.univ.filter stop).min' hne ∈ Finset.univ.filter stop :=
            Finset.min'_mem _ _
          generalize (Finset.univ.filter stop).min' hne = m at hm ⊢
          rw [hS] at hm
          obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hm
          rw [← hj']
          simp only [Fin.coe_succEmb, Fin.succ_le_succ_iff]
          exact Finset.min'_le _ _ hj
      rw [hmin]
      rfl
    · have hne : ¬ (Finset.univ.filter stop).Nonempty := by
        rw [hS]; simpa using hT
      rw [dif_neg hne, dif_neg hT]

/-- The reward of the rule stopping at the first index `i` with `x i ∈ P i`. -/
private noncomputable def qldpR {n : ℕ} (P : Fin n → Set ℝ) (x : Fin n → ℝ) : ℝ :=
  firstReward (fun i => x i ∈ P i) x

private lemma qldpR_zero (P : Fin 0 → Set ℝ) (x : Fin 0 → ℝ) : qldpR P x = 0 := by
  classical
  unfold qldpR firstReward
  rw [dif_neg]
  simp

open Classical in
private lemma qldpR_succ {k : ℕ} (P : Fin (k + 1) → Set ℝ) (x : Fin (k + 1) → ℝ) :
    qldpR P x = if x 0 ∈ P 0 then x 0 else qldpR (fun j => P j.succ) (Fin.tail x) := by
  unfold qldpR
  rw [qldp_firstReward_succ]
  rfl

open Classical in
private lemma qldpR_measurable : ∀ {n : ℕ} (P : Fin n → Set ℝ), (∀ i, MeasurableSet (P i)) →
    Measurable (qldpR P)
  | 0, P, _ => by
    have : qldpR P = fun _ => 0 := funext (fun x => qldpR_zero P x)
    rw [this]; exact measurable_const
  | k + 1, P, hP => by
    have : qldpR P = fun x => if x 0 ∈ P 0 then x 0 else
        qldpR (fun j => P j.succ) (Fin.tail x) := funext (fun x => qldpR_succ P x)
    rw [this]
    have htail : Measurable (fun x : Fin (k + 1) → ℝ => Fin.tail x) :=
      measurable_pi_lambda _ (fun j => measurable_pi_apply _)
    exact Measurable.ite ((hP 0).preimage (measurable_pi_apply 0)) (measurable_pi_apply 0)
      ((qldpR_measurable (fun j => P j.succ) (fun j => hP j.succ)).comp htail)

private instance qldp_iid_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    IsProbabilityMeasure (SamuelCahnProphet.IID.iidLaw μ k) := by
  unfold SamuelCahnProphet.IID.iidLaw; infer_instance

open Classical in
private lemma qldp_value_succ (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ}
    (P : Fin (k + 1) → Set ℝ) (hP : ∀ i, MeasurableSet (P i)) :
    ∫⁻ x, ENNReal.ofReal (qldpR P x) ∂(SamuelCahnProphet.IID.iidLaw μ (k + 1)) =
      ∫⁻ a, (if a ∈ P 0 then ENNReal.ofReal a else
        ∫⁻ y, ENNReal.ofReal (qldpR (fun j => P j.succ) y)
          ∂(SamuelCahnProphet.IID.iidLaw μ k)) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hmp : MeasurePreserving e (SamuelCahnProphet.IID.iidLaw μ (k + 1))
      (μ.prod (SamuelCahnProphet.IID.iidLaw μ k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0
  let G : ℝ × (Fin k → ℝ) → ENNReal := fun p =>
    if p.1 ∈ P 0 then ENNReal.ofReal p.1 else
      ENNReal.ofReal (qldpR (fun j => P j.succ) p.2)
  have hG : Measurable G := by
    refine Measurable.ite ((hP 0).preimage measurable_fst) ?_ ?_
    · exact ENNReal.measurable_ofReal.comp measurable_fst
    · exact ENNReal.measurable_ofReal.comp
        ((qldpR_measurable _ (fun j => hP j.succ)).comp measurable_snd)
  have hpt : ∀ x, ENNReal.ofReal (qldpR P x) = G (e x) := by
    intro x
    have he : e x = (x 0, Fin.tail x) := by
      refine Prod.ext rfl (funext fun j => ?_)
      simp [e, Fin.tail]
    rw [qldpR_succ, he]
    simp only [G]
    split_ifs <;> rfl
  calc ∫⁻ x, ENNReal.ofReal (qldpR P x) ∂(SamuelCahnProphet.IID.iidLaw μ (k + 1))
      = ∫⁻ x, G (e x) ∂(SamuelCahnProphet.IID.iidLaw μ (k + 1)) := by
        simp_rw [hpt]
    _ = ∫⁻ p, G p ∂(μ.prod (SamuelCahnProphet.IID.iidLaw μ k)) :=
        hmp.lintegral_comp_emb e.measurableEmbedding G
    _ = ∫⁻ a, ∫⁻ y, G (a, y) ∂(SamuelCahnProphet.IID.iidLaw μ k) ∂μ :=
        lintegral_prod G hG.aemeasurable
    _ = _ := by
        congr 1
        funext a
        simp only [G]
        split_ifs
        · simp [SamuelCahnProphet.IID.iidLaw]
        · rfl

private lemma qldp_dpW_nonneg (μ : Measure ℝ) : ∀ k, 0 ≤ dpW μ k
  | 0 => le_refl _
  | k + 1 => by
    show 0 ≤ ∫ x, max x (dpW μ k) ∂μ
    exact integral_nonneg (fun x => (qldp_dpW_nonneg μ k).trans (le_max_right _ _))

private lemma qldp_dpW_succ (μ : Measure ℝ) (hμint : Integrable (fun x : ℝ => x) μ)
    [IsProbabilityMeasure μ] (k : ℕ) :
    ENNReal.ofReal (dpW μ (k + 1)) = ∫⁻ a, ENNReal.ofReal (max a (dpW μ k)) ∂μ := by
  show ENNReal.ofReal (∫ x, max x (dpW μ k) ∂μ) = _
  have hint : Integrable (fun x : ℝ => max x (dpW μ k)) μ :=
    hμint.sup (integrable_const (dpW μ k))
  rw [ofReal_integral_eq_lintegral_ofReal hint]
  exact Filter.Eventually.of_forall
    (fun x => (qldp_dpW_nonneg μ k).trans (le_max_right _ _))

private lemma qldp_tauDP_zero (μ : Measure ℝ) (k : ℕ) : tauDP μ (k + 1) 0 = dpW μ k := by
  simp [tauDP]

private lemma qldp_tauDP_succ (μ : Measure ℝ) (k : ℕ) (j : Fin k) :
    tauDP μ (k + 1) j.succ = tauDP μ k j := by
  simp only [tauDP, Fin.val_succ]
  congr 1
  omega

open Classical in
private lemma qldp_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμint : Integrable (fun x : ℝ => x) μ) :
    ∀ (k : ℕ) (P : Fin k → Set ℝ), (∀ i, MeasurableSet (P i)) →
      ∫⁻ x, ENNReal.ofReal (qldpR P x) ∂(SamuelCahnProphet.IID.iidLaw μ k) ≤
        ENNReal.ofReal (dpW μ k)
  | 0, P, _ => by
    simp [qldpR_zero]
  | k + 1, P, hP => by
    rw [qldp_value_succ μ P hP, qldp_dpW_succ μ hμint k]
    apply lintegral_mono
    intro a
    dsimp only
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · exact (qldp_upper μ hμint k _ (fun j => hP j.succ)).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))

open Classical in
private lemma qldp_exact (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμint : Integrable (fun x : ℝ => x) μ) :
    ∀ (k : ℕ) (P : Fin k → Set ℝ), (∀ i, MeasurableSet (P i)) →
      (∀ i, Set.Ioi (tauDP μ k i) ⊆ P i ∧ P i ⊆ Set.Ici (tauDP μ k i)) →
      ∫⁻ x, ENNReal.ofReal (qldpR P x) ∂(SamuelCahnProphet.IID.iidLaw μ k) =
        ENNReal.ofReal (dpW μ k)
  | 0, P, _, _ => by
    simp [qldpR_zero, dpW]
  | k + 1, P, hP, hsand => by
    rw [qldp_value_succ μ P hP, qldp_dpW_succ μ hμint k]
    have ih := qldp_exact μ hμint k (fun j => P j.succ) (fun j => hP j.succ)
      (fun j => by rw [← qldp_tauDP_succ μ k j]; exact hsand j.succ)
    rw [ih]
    congr 1
    funext a
    have h0 := hsand 0
    rw [qldp_tauDP_zero] at h0
    split_ifs with ha
    · have : dpW μ k ≤ a := h0.2 ha
      rw [max_eq_left this]
    · have : a ≤ dpW μ k := by
        by_contra hlt
        exact ha (h0.1 (lt_of_not_ge hlt))
      rw [max_eq_right this]

private lemma qldp_stopReward_eq {n : ℕ} (τ : Fin n → ℝ) :
    stopReward τ = qldpR (fun i => Set.Ici (τ i)) := rfl


private instance qldp_unif01_sf : SigmaFinite unif01 := by
  unfold unif01; infer_instance

private instance qldp_qLaw_sf (n : ℕ) (ε : ℕ → ℝ) (i : ℕ) : SigmaFinite (qLaw n ε i) := by
  unfold qLaw; infer_instance

private lemma qldp_ruleReward_eq (μ : Measure ℝ) {n : ℕ} (q u x : Fin n → ℝ) :
    ruleReward μ q x u = qldpR (fun i => {y | stopQ μ (q i) y (u i)}) x := rfl

private lemma qldp_stopQ_meas (μ : Measure ℝ) (a b : ℝ) : MeasurableSet {y | stopQ μ a y b} := by
  unfold stopQ
  exact (measurableSet_lt measurable_const measurable_id).union
    ((measurableSet_eq_fun measurable_id measurable_const).inter (MeasurableSet.const _))

private lemma qldp_ruleValue_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμint : Integrable (fun x : ℝ => x) μ) {n : ℕ} (q : Fin n → ℝ) :
    ruleValue μ q ≤ ENNReal.ofReal (dpW μ n) := by
  unfold ruleValue
  rw [← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  have hU : (Measure.pi (fun _ : Fin n => unif01)) Set.univ = 1 := by
    rw [Measure.pi_univ]
    simp [unif01, Real.volume_Icc]
  have hb : ∀ u : Fin n → ℝ, ∫⁻ x, ENNReal.ofReal (ruleReward μ q x u)
      ∂(SamuelCahnProphet.IID.iidLaw μ n) ≤ ENNReal.ofReal (dpW μ n) := fun u =>
    qldp_upper μ hμint n _ (fun i => qldp_stopQ_meas μ (q i) (u i))
  calc _ ≤ ∫⁻ u, ENNReal.ofReal (dpW μ n) ∂(Measure.pi (fun _ : Fin n => unif01)) :=
        lintegral_mono fun u => hb u
    _ = _ := by rw [lintegral_const, hU, mul_one]

private lemma qldp_eps_le_one {n : ℕ} (ε : ℕ → ℝ) (hεn : ε n = 1)
    (hεmono : ∀ i < n, ε i < ε (i + 1)) (i : ℕ) (hi : i ≤ n) : ε i ≤ 1 := by
  have key : ∀ k, i + k ≤ n → ε i ≤ ε (i + k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hεmono (i + k) (by omega)).le
  have := key (n - i) (by omega)
  rw [Nat.add_sub_cancel' hi, hεn] at this
  exact this

private lemma qldp_psi_nonneg {n : ℕ} {x : ℝ} (hx : x ≤ 1) (hn : 1 ≤ n) : 0 ≤ psi n x := by
  unfold psi
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)

private lemma qldp_qLaw_le_one {n : ℕ} (hn : 2 ≤ n) (ε : ℕ → ℝ) (hεn : ε n = 1)
    (hεmono : ∀ i < n, ε i < ε (i + 1)) (j : ℕ) (hj : j < n) :
    qLaw n ε (j + 1) Set.univ ≤ 1 := by
  have hb : ε (j + 1) ≤ 1 := qldp_eps_le_one ε hεn hεmono (j + 1) hj
  have hab : ε j ≤ ε (j + 1) := (hεmono j hj).le
  have hpsi : ∀ x ∈ Set.Icc (ε j) (ε (j + 1)), 0 ≤ psi n x := fun x hx =>
    qldp_psi_nonneg (hx.2.trans hb) (by omega)
  have hcont : Continuous (psi n) := by unfold psi; fun_prop
  have hgam : gam n ε (j + 1) = ∫ x in Set.Icc (ε j) (ε (j + 1)), psi n x := by
    unfold gam
    simp only [Nat.add_sub_cancel]
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  have hgam0 : 0 ≤ gam n ε (j + 1) := by
    rw [hgam]; exact setIntegral_nonneg measurableSet_Icc hpsi
  unfold qLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, Nat.add_sub_cancel, ← hgam]
    exact ENNReal.ofReal_le_one.mpr (div_self_le_one _)
  · exact hcont.integrableOn_Icc.div_const _
  · exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => div_nonneg (hpsi x hx) hgam0

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hμint : Integrable (fun x : ℝ => x) μ) {n : ℕ} (hn : 2 ≤ n) (ε : ℕ → ℝ) (hε0 : ε 0 = 0) (hεn : ε n = 1)
    (hεmono : ∀ i < n, ε i < ε (i + 1)) :
    quantileValue μ n ε ≤
      ∫⁻ x, ENNReal.ofReal (stopReward (tauDP μ n) x) ∂(SamuelCahnProphet.IID.iidLaw μ n) := by
  have hD : ∫⁻ x, ENNReal.ofReal (stopReward (tauDP μ n) x) ∂(SamuelCahnProphet.IID.iidLaw μ n) =
      ENNReal.ofReal (dpW μ n) := by
    rw [qldp_stopReward_eq]
    exact qldp_exact μ hμint n _ (fun i => measurableSet_Ici)
      (fun i => ⟨Set.Ioi_subset_Ici_self, le_refl _⟩)
  rw [hD]
  unfold quantileValue
  calc _ ≤ ∫⁻ q, ENNReal.ofReal (dpW μ n) ∂(Measure.pi (fun j : Fin n => qLaw n ε (j.val + 1))) :=
        lintegral_mono fun q => qldp_ruleValue_le μ hμint q
    _ = ENNReal.ofReal (dpW μ n) *
          (Measure.pi (fun j : Fin n => qLaw n ε (j.val + 1))) Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal (dpW μ n) * 1 := by
        gcongr
        rw [Measure.pi_univ]
        exact Finset.prod_le_one' fun j _ => qldp_qLaw_le_one hn ε hεn hεmono j.val j.isLt
    _ = _ := mul_one _