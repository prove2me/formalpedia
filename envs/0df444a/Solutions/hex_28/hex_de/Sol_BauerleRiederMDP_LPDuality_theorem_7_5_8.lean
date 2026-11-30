-- Prove2me | solution 1 for BauerleRiederMDP.LPDuality.theorem_7_5_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:38:26.202568+00:00
-- url     : https://prove2.me/submissions/e864b653-e821-49fd-85cc-7e7762ae81ca

import Mathlib
import Definitions.hex_c2.hex_e6.Def_MDPFinance_LPDuality_Model
import Definitions.hex_ba.hex_46.Def_MDPFinance_LPDuality_Bounding
import Definitions.hex_a2.hex_73.Def_MDPFinance_LPDuality_Value
import Definitions.hex_e0.hex_46.Def_MDPFinance_LPDuality_LP
import Definitions.hex_60.hex_4b.Def_BauerleRiederMDP_LPDuality_stateLaw
import Definitions.hex_e5.hex_e8.Def_BauerleRiederMDP_LPDuality_occupationMeasure
import Theorems.hex_8c.hex_47.Thm_BauerleRiederMDP_LPDuality_occupationMeasure_mem_ZD
import Theorems.hex_f7.hex_1a.Thm_MDPFinance_LPDuality_theorem_7_5_6

open MeasureTheory ProbabilityTheory MDPFinance.LPDuality Filter Topology

namespace SD758Aux

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

theorem coe_sup_zero (a : ℝ) : (((a:ℝ):EReal) ⊔ 0).toENNReal = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [sup_eq_right.2 (EReal.coe_nonpos.2 h)]; simp [ENNReal.ofReal_of_nonpos h]
  · rw [sup_eq_left.2 (EReal.coe_nonneg.2 h)]; exact EReal.real_coe_toENNReal a

theorem ereal_int (μ : Measure E) (g : E → ℝ) (hg : Integrable g μ) :
    erealIntegral μ (fun x => (g x : EReal)) = ((∫ x, g x ∂μ : ℝ) : EReal) := by
  unfold erealIntegral
  have h1 : ∀ x, ((g x : EReal) ⊔ 0).toENNReal = ENNReal.ofReal (g x) := fun x => coe_sup_zero _
  have h2 : ∀ x, ((-(g x : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-g x) := fun x => by
    rw [← EReal.coe_neg]; exact coe_sup_zero _
  simp_rw [h1, h2]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  have f1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le_abs_self (g x)))
      (by simpa [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm g).1 hg.2)).ne
  have f2 : ∫⁻ x, ENNReal.ofReal (-g x) ∂μ ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (neg_le_abs (g x)))
      (by simpa [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm g).1 hg.2)).ne
  rw [← EReal.coe_ennreal_toReal f1, ← EReal.coe_ennreal_toReal f2, ← EReal.coe_neg,
    ← EReal.coe_add, sub_eq_add_neg]

theorem ereal_mono (μ : Measure E) (u w : E → EReal) (h : ∀ x, u x ≤ w x) :
    erealIntegral μ u ≤ erealIntegral μ w := by
  unfold erealIntegral
  apply add_le_add
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono fun x => EReal.toENNReal_le_toENNReal (sup_le_sup_right (h x) 0))
  · exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono fun x => EReal.toENNReal_le_toENNReal
        (sup_le_sup_right (EReal.neg_le_neg_iff.2 (h x)) 0)))

theorem intQb (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (xa : E × A) (hxa : xa ∈ M.D) :
    Integrable b (M.Q xa) := by
  have hlt : ∫⁻ x', ENNReal.ofReal (b x') ∂(M.Q xa) < ⊤ :=
    lt_of_le_of_lt (hb.hQ xa hxa) ENNReal.ofReal_lt_top
  exact ⟨hb.hb_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hb.hb_nonneg _)).2 hlt⟩

theorem intQb_le (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (xa : E × A) (hxa : xa ∈ M.D) :
    ∫ x', b x' ∂(M.Q xa) ≤ αb * b xa.1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hb.hb_nonneg)
    hb.hb_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hb.hαb (hb.hb_nonneg _)) (hb.hQ xa hxa)

theorem intQ (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (v : E → ℝ) (hvm : Measurable v) (c : ℝ)
    (hv : ∀ x, |v x| ≤ c * b x) (xa : E × A) (hxa : xa ∈ M.D) :
    Integrable v (M.Q xa) :=
  ((intQb M b cr αb hb xa hxa).const_mul c).mono' hvm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hv x)

theorem int_bound (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (v : E → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ x, |v x| ≤ c * b x) (xa : E × A) (hxa : xa ∈ M.D) :
    |∫ x', v x' ∂(M.Q xa)| ≤ c * (αb * b xa.1) := by
  have h1 : ‖∫ x', v x' ∂(M.Q xa)‖ ≤ ∫ x', c * b x' ∂(M.Q xa) :=
    norm_integral_le_of_norm_le ((intQb M b cr αb hb xa hxa).const_mul c) (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hv x)
  rw [integral_const_mul] at h1
  rw [← Real.norm_eq_abs]
  exact h1.trans (mul_le_mul_of_nonneg_left (intQb_le M b cr αb hb xa hxa) hc)

theorem L_coe (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (v : E → ℝ) (hvm : Measurable v) (c : ℝ)
    (hv : ∀ x, |v x| ≤ c * b x) (xa : E × A) (hxa : xa ∈ M.D) :
    L M (fun x => (v x : EReal)) xa = ((M.r xa + M.β * ∫ x', v x' ∂(M.Q xa) : ℝ) : EReal) := by
  unfold L
  rw [ereal_int _ _ (intQ M b cr αb hb v hvm c hv xa hxa)]
  norm_cast

/-- one-sided contraction estimate for `T`. -/
theorem T_contr (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (v w v' w' : E → ℝ) (hvm : Measurable v)
    (hwm : Measurable w) (c : ℝ) (hv : ∀ x, |v x| ≤ c * b x) (hw : ∀ x, |w x| ≤ c * b x)
    (d : ℝ) (hd : 0 ≤ d) (hvw : ∀ x, |v x - w x| ≤ d * b x)
    (hv' : T M (fun x => (v x : EReal)) = fun x => (v' x : EReal))
    (hw' : T M (fun x => (w x : EReal)) = fun x => (w' x : EReal)) (x : E) :
    v' x ≤ w' x + M.β * αb * d * b x := by
  have hβ := M.hβ0
  have key : T M (fun x => (v x : EReal)) x ≤ ((w' x + M.β * αb * d * b x : ℝ) : EReal) := by
    unfold T
    refine iSup₂_le fun a ha => ?_
    have hxa : (x, a) ∈ M.D := ha
    rw [L_coe M b cr αb hb v hvm c hv _ hxa]
    have hLw : L M (fun x => (w x : EReal)) (x, a) ≤ (w' x : EReal) := by
      have e : (w' x : EReal) = T M (fun x => (w x : EReal)) x := by rw [hw']
      rw [e]
      exact le_iSup₂ (f := fun a (_ : a ∈ M.Dx x) => L M (fun x => (w x : EReal)) (x, a)) a ha
    rw [L_coe M b cr αb hb w hwm c hw _ hxa] at hLw
    have hLw' := EReal.coe_le_coe_iff.1 hLw
    have hdiff : ∫ x', v x' ∂(M.Q (x, a)) - ∫ x', w x' ∂(M.Q (x, a)) ≤ d * (αb * b x) := by
      rw [← integral_sub (intQ M b cr αb hb v hvm c hv _ hxa) (intQ M b cr αb hb w hwm c hw _ hxa)]
      exact (le_abs_self _).trans (int_bound M b cr αb hb (fun y => v y - w y) d hd hvw _ hxa)
    apply EReal.coe_le_coe_iff.2
    have := mul_le_mul_of_nonneg_left hdiff hβ.le
    nlinarith
  rw [hv'] at key
  exact EReal.coe_le_coe_iff.1 key

theorem T_contr_abs (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (v w v' w' : E → ℝ) (hvm : Measurable v)
    (hwm : Measurable w) (c : ℝ) (hv : ∀ x, |v x| ≤ c * b x) (hw : ∀ x, |w x| ≤ c * b x)
    (d : ℝ) (hd : 0 ≤ d) (hvw : ∀ x, |v x - w x| ≤ d * b x)
    (hv' : T M (fun x => (v x : EReal)) = fun x => (v' x : EReal))
    (hw' : T M (fun x => (w x : EReal)) = fun x => (w' x : EReal)) (x : E) :
    |v' x - w' x| ≤ M.β * αb * d * b x := by
  have h1 := T_contr M b cr αb hb v w v' w' hvm hwm c hv hw d hd hvw hv' hw' x
  have h2 := T_contr M b cr αb hb w v w' v' hwm hvm c hw hv d hd
    (fun y => by rw [abs_sub_comm]; exact hvw y) hw' hv' x
  rw [abs_le]; constructor <;> linarith

theorem normb_le (b : E → ℝ) (hb1 : ∀ x, 1 ≤ b x) (u : E → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ x, |u x| ≤ d * b x) : normb b u ≤ d := by
  unfold normb
  refine Real.iSup_le (fun x => ?_) hd
  have hbx : 0 < b x := lt_of_lt_of_le one_pos (hb1 x)
  rw [div_le_iff₀ hbx]; exact h x

theorem normb_nonneg (b : E → ℝ) (hb1 : ∀ x, 1 ≤ b x) (u : E → ℝ) : 0 ≤ normb b u := by
  unfold normb
  exact Real.iSup_nonneg fun x => div_nonneg (abs_nonneg _) (le_trans zero_le_one (hb1 x))

/-- Banach fixed point for `T` in `IM`. -/
theorem fixed_point (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hb1 : ∀ x, 1 ≤ b x) (hαb : M.β * αb < 1)
    (IMs : Set (E → ℝ)) (hIM : IsClosedSubspaceOf b IMs)
    (hT : ∀ v ∈ IMs, ∃ w ∈ IMs, T M (fun x => (v x : EReal)) = fun x => (w x : EReal)) :
    ∃ v ∈ IMs, T M (fun x => (v x : EReal)) = fun x => (v x : EReal) := by
  set q := M.β * αb with hq
  have hq0 : 0 ≤ q := mul_nonneg M.hβ0.le hb.hαb
  let step : {v // v ∈ IMs} → {v // v ∈ IMs} := fun v =>
    ⟨Classical.choose (hT v.1 v.2), (Classical.choose_spec (hT v.1 v.2)).1⟩
  have hstep : ∀ v : {v // v ∈ IMs}, T M (fun x => (v.1 x : EReal)) =
      fun x => ((step v).1 x : EReal) := fun v => (Classical.choose_spec (hT v.1 v.2)).2
  let s : ℕ → E → ℝ := fun n => (step^[n] ⟨0, hIM.2.1⟩).1
  have hsI : ∀ n, s n ∈ IMs := fun n => (step^[n] ⟨0, hIM.2.1⟩).2
  have hsT : ∀ n, T M (fun x => (s n x : EReal)) = fun x => (s (n + 1) x : EReal) := by
    intro n
    have := hstep (step^[n] ⟨0, hIM.2.1⟩)
    simp only [s, Function.iterate_succ_apply']
    exact this
  have hsB : ∀ n, s n ∈ IBb b := fun n => hIM.1 (hsI n)
  have hsm : ∀ n, Measurable (s n) := fun n => (hsB n).1
  -- uniform constant for pairs
  obtain ⟨d0, hd0, hd0b⟩ := (hsB 1).2
  have hs0 : s 0 = 0 := rfl
  -- a common bound for all pairs: we use per-pair bounds
  have hinc : ∀ n, ∀ x, |s (n + 1) x - s n x| ≤ q ^ n * d0 * b x := by
    intro n
    induction n with
    | zero => intro x; simpa [hs0] using hd0b x
    | succ n ih =>
      intro x
      obtain ⟨c1, hc1, hc1b⟩ := (hsB (n + 1)).2
      obtain ⟨c2, hc2, hc2b⟩ := (hsB n).2
      have hcb : ∀ y, |s (n+1) y| ≤ (c1 + c2) * b y := fun y => by
        have := hb.hb_nonneg y; nlinarith [hc1b y]
      have hcb' : ∀ y, |s n y| ≤ (c1 + c2) * b y := fun y => by
        have := hb.hb_nonneg y; nlinarith [hc2b y]
      have := T_contr_abs M b cr αb hb (s (n + 1)) (s n) (s (n + 2)) (s (n + 1)) (hsm _) (hsm _)
        (c1 + c2) hcb hcb' (q ^ n * d0) (mul_nonneg (pow_nonneg hq0 _) hd0) ih
        (hsT (n + 1)) (hsT n) x
      calc |s (n + 1 + 1) x - s (n + 1) x| ≤ M.β * αb * (q ^ n * d0) * b x := this
        _ = q ^ (n + 1) * d0 * b x := by rw [hq]; ring
  have hdist : ∀ x n, dist (s n x) (s (n + 1) x) ≤ (d0 * b x) * q ^ n := fun x n => by
    rw [Real.dist_eq, abs_sub_comm]
    calc _ ≤ q ^ n * d0 * b x := hinc n x
      _ = _ := by ring
  have hcau : ∀ x, ∃ a, Tendsto (fun n => s n x) atTop (𝓝 a) := fun x =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (d0 * b x) hαb (hdist x))
  choose v hv using hcau
  have hvn : ∀ n x, |s n x - v x| ≤ (d0 * q ^ n / (1 - q)) * b x := fun n x => by
    have := dist_le_of_le_geometric_of_tendsto q (d0 * b x) hαb (hdist x) (hv x) n
    rw [Real.dist_eq] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hq1 : 0 < 1 - q := by linarith
  have hvm : Measurable v :=
    measurable_of_tendsto_metrizable hsm (tendsto_pi_nhds.2 hv)
  have hvB : v ∈ IBb b := by
    refine ⟨hvm, d0 / (1 - q), div_nonneg hd0 hq1.le, fun x => ?_⟩
    have := hvn 0 x
    simp only [hs0, Pi.zero_apply, zero_sub, abs_neg, pow_zero, mul_one] at this
    exact this
  have hvI : v ∈ IMs := by
    refine hIM.2.2.2.2 s v hsI hvB ?_
    have hlim : Tendsto (fun n => d0 * q ^ n / (1 - q)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hαb).const_mul d0
      simpa using this.div_const (1 - q)
    refine squeeze_zero (fun n => normb_nonneg b hb1 _) (fun n => ?_) hlim
    exact normb_le b hb1 _ _ (div_nonneg (mul_nonneg hd0 (pow_nonneg hq0 _)) hq1.le)
      (fun x => hvn n x)
  obtain ⟨w, hwI, hw⟩ := hT v hvI
  refine ⟨v, hvI, ?_⟩
  rw [hw]
  have hwv : w = v := by
    funext x
    obtain ⟨c1, hc1, hc1b⟩ := hvB.2
    have key : ∀ n, |w x - s (n + 1) x| ≤ q * (d0 * q ^ n / (1 - q)) * b x := by
      intro n
      obtain ⟨c2, hc2, hc2b⟩ := (hsB n).2
      have hcb : ∀ y, |v y| ≤ (c1 + c2) * b y := fun y => by
        have := hb.hb_nonneg y; nlinarith [hc1b y]
      have hcb' : ∀ y, |s n y| ≤ (c1 + c2) * b y := fun y => by
        have := hb.hb_nonneg y; nlinarith [hc2b y]
      exact T_contr_abs M b cr αb hb v (s n) w (s (n + 1)) hvm (hsm n) (c1 + c2) hcb hcb'
        _ (div_nonneg (mul_nonneg hd0 (pow_nonneg hq0 _)) hq1.le)
        (fun y => by rw [abs_sub_comm]; exact hvn n y) hw (hsT n) x
    have hlim : Tendsto (fun n => q * (d0 * q ^ n / (1 - q)) * b x) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hαb).const_mul d0
      have := ((this.div_const (1 - q)).const_mul q).mul_const (b x)
      simpa using this
    have h1 : Tendsto (fun n => s (n + 1) x) atTop (𝓝 (w x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
      rw [Real.norm_eq_abs, abs_sub_comm]; exact key n
    exact tendsto_nhds_unique h1 ((hv x).comp (tendsto_add_atTop_nat 1))
  rw [hwv]

/-- real-valued `n`-stage rewards. -/
noncomputable def jr (M : MarkovDecisionModel E A) : (ℕ → E → A) → ℕ → E → ℝ
  | _, 0 => fun _ => 0
  | π, (n + 1) => fun x => M.r (x, π 0 x) + M.β * ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x))

theorem jr_props (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (n : ℕ) :
    ∀ π, IsPolicyOf M π → Measurable (jr M π n) ∧
      (∀ x, |jr M π n x| ≤ cr / (1 - M.β * αb) * b x) ∧
      ∀ x, Jnpi M M.r π n x = (jr M π n x : EReal) := by
  have hq1 : 0 < 1 - M.β * αb := by linarith
  have hK : 0 ≤ cr / (1 - M.β * αb) := div_nonneg hb.hcr hq1.le
  induction n with
  | zero =>
    intro π _
    refine ⟨measurable_const, fun x => ?_, fun x => ?_⟩
    · simp only [jr, abs_zero]; exact mul_nonneg hK (hb.hb_nonneg x)
    · simp [jr, Jnpi]
  | succ n ih =>
    intro π hπ
    have hπ' : IsPolicyOf M (fun k => π (k + 1)) := fun k => hπ (k + 1)
    obtain ⟨hm, hbd, heq⟩ := ih _ hπ'
    have hφ : Measurable (fun x : E => (x, π 0 x)) := measurable_id.prodMk (hπ 0).1
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · exact (M.hr_meas.comp hφ).add (measurable_const.mul
        ((hm.stronglyMeasurable.integral_kernel).comp_measurable hφ).measurable)
    · show |M.r (x, π 0 x) + M.β * ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x))| ≤ _
      have h1 := hb.hr _ ((hπ 0).2 x)
      have h2 := int_bound M b cr αb hb _ _ hK hbd _ ((hπ 0).2 x)
      have hβ := M.hβ0
      have hbx := hb.hb_nonneg x
      have e : cr / (1 - M.β * αb) = cr + M.β * αb * (cr / (1 - M.β * αb)) := by
        field_simp; ring
      calc _ ≤ |M.r (x, π 0 x)| + |M.β * ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x))| :=
            abs_add_le _ _
        _ = |M.r (x, π 0 x)| + M.β * |∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x))| := by
            rw [abs_mul, abs_of_pos hβ]
        _ ≤ cr * b x + M.β * (cr / (1 - M.β * αb) * (αb * b x)) := by gcongr
        _ = (cr + M.β * αb * (cr / (1 - M.β * αb))) * b x := by ring
        _ = _ := by rw [← e]
    · show (M.r (x, π 0 x) : EReal) + (M.β : EReal) *
          erealIntegral (M.Q (x, π 0 x)) (Jnpi M M.r (fun k => π (k + 1)) n) = _
      have : Jnpi M M.r (fun k => π (k + 1)) n = fun y => (jr M (fun k => π (k + 1)) n y : EReal) :=
        funext heq
      rw [this, ereal_int _ _ (intQ M b cr αb hb _ hm _ hbd _ ((hπ 0).2 x))]
      show _ = ((M.r (x, π 0 x) + M.β * ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x)) : ℝ) : EReal)
      norm_cast

theorem jr_upper (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (v : E → ℝ) (hvm : Measurable v)
    (c : ℝ) (hc : 0 ≤ c) (hv : ∀ x, |v x| ≤ c * b x)
    (hsub : ∀ xa ∈ M.D, M.r xa + M.β * ∫ x', v x' ∂(M.Q xa) ≤ v xa.1) (n : ℕ) :
    ∀ π, IsPolicyOf M π → ∀ x, jr M π n x ≤ v x + (M.β * αb) ^ n * c * b x := by
  induction n with
  | zero =>
    intro π _ x
    simp only [jr, pow_zero, one_mul]
    have := hv x; rw [abs_le] at this; linarith
  | succ n ih =>
    intro π hπ x
    have hπ' : IsPolicyOf M (fun k => π (k + 1)) := fun k => hπ (k + 1)
    obtain ⟨hm, hbd, -⟩ := jr_props M b cr αb hb hαb n _ hπ'
    have hxa := (hπ 0).2 x
    have hβ := M.hβ0
    show M.r (x, π 0 x) + M.β * ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x)) ≤ _
    have hI1 := intQ M b cr αb hb _ hm _ hbd _ hxa
    have hI2 := intQ M b cr αb hb v hvm c hv _ hxa
    have hI3 := intQb M b cr αb hb _ hxa
    have hmono : ∫ x', jr M (fun k => π (k + 1)) n x' ∂(M.Q (x, π 0 x)) ≤
        ∫ x', (v x' + (M.β * αb) ^ n * c * b x') ∂(M.Q (x, π 0 x)) :=
      integral_mono hI1 (hI2.add (hI3.const_mul _)) (fun y => ih _ hπ' y)
    rw [integral_add hI2 (hI3.const_mul _), integral_const_mul] at hmono
    have hb2 := intQb_le M b cr αb hb _ hxa
    have hs := hsub _ hxa
    have hq : 0 ≤ (M.β * αb) ^ n * c := mul_nonneg (pow_nonneg (mul_nonneg hβ.le hb.hαb) _) hc
    have h3 := mul_le_mul_of_nonneg_left hb2 hq
    have h4 := mul_le_mul_of_nonneg_left hmono hβ.le
    calc _ ≤ M.r (x, π 0 x) + M.β * (∫ x', v x' ∂(M.Q (x, π 0 x)) +
          (M.β * αb) ^ n * c * ∫ x', b x' ∂(M.Q (x, π 0 x))) := by linarith
      _ ≤ v x + M.β * ((M.β * αb) ^ n * c * (αb * b x)) := by
          have := mul_le_mul_of_nonneg_left h3 hβ.le; simp only at hs; nlinarith
      _ = _ := by ring

theorem jr_stat (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (v : E → ℝ) (hvm : Measurable v)
    (c : ℝ) (hc : 0 ≤ c) (hv : ∀ x, |v x| ≤ c * b x) (f : E → A) (hf : IsDecisionRuleOf M f)
    (hfix : ∀ x, M.r (x, f x) + M.β * ∫ x', v x' ∂(M.Q (x, f x)) = v x) (n : ℕ) :
    ∀ x, |jr M (fun _ => f) n x - v x| ≤ (M.β * αb) ^ n * c * b x := by
  have hpol : IsPolicyOf M (fun _ => f) := fun _ => hf
  induction n with
  | zero =>
    intro x
    simp only [jr, pow_zero, one_mul, zero_sub, abs_neg]; exact hv x
  | succ n ih =>
    intro x
    obtain ⟨hm, hbd, -⟩ := jr_props M b cr αb hb hαb n _ hpol
    have hxa := hf.2 x
    have hβ := M.hβ0
    show |M.r (x, f x) + M.β * ∫ x', jr M (fun _ => f) n x' ∂(M.Q (x, f x)) - v x| ≤ _
    have e : M.r (x, f x) + M.β * ∫ x', jr M (fun _ => f) n x' ∂(M.Q (x, f x)) - v x =
        M.β * ∫ x', (jr M (fun _ => f) n x' - v x') ∂(M.Q (x, f x)) := by
      rw [integral_sub (intQ M b cr αb hb _ hm _ hbd _ hxa) (intQ M b cr αb hb v hvm c hv _ hxa)]
      have := hfix x; linarith
    rw [e, abs_mul, abs_of_pos hβ]
    have hq : 0 ≤ (M.β * αb) ^ n * c := mul_nonneg (pow_nonneg (mul_nonneg hβ.le hb.hαb) _) hc
    have := int_bound M b cr αb hb _ _ hq ih _ hxa
    calc M.β * |∫ x', (jr M (fun _ => f) n x' - v x') ∂(M.Q (x, f x))|
        ≤ M.β * ((M.β * αb) ^ n * c * (αb * b x)) := by gcongr
      _ = _ := by ring

theorem Jinfpi_le (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (v : E → ℝ) (hvm : Measurable v)
    (c : ℝ) (hc : 0 ≤ c) (hv : ∀ x, |v x| ≤ c * b x)
    (hsub : ∀ xa ∈ M.D, M.r xa + M.β * ∫ x', v x' ∂(M.Q xa) ≤ v xa.1)
    (π : ℕ → E → A) (hπ : IsPolicyOf M π) (x : E) :
    Jinfpi M M.r π x ≤ (v x : EReal) := by
  unfold Jinfpi
  have heq : ∀ n, Jnpi M M.r π n x = (jr M π n x : EReal) := fun n =>
    (jr_props M b cr αb hb hαb n π hπ).2.2 x
  simp_rw [heq]
  have hq0 : 0 ≤ M.β * αb := mul_nonneg M.hβ0.le hb.hαb
  have hlim : Tendsto (fun n => ((v x + (M.β * αb) ^ n * c * b x : ℝ) : EReal)) atTop
      (𝓝 (v x : EReal)) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hαb).mul_const c).mul_const (b x)
    have := tendsto_const_nhds (x := v x) |>.add this
    simp only [zero_mul, add_zero] at this
    exact (continuous_coe_real_ereal.tendsto _).comp this
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    EReal.coe_le_coe_iff.2 (jr_upper M b cr αb hb hαb v hvm c hc hv hsub n π hπ x))

theorem Jinfpi_stat (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ)
    (hb : IsBoundingFunction M b cr αb) (hαb : M.β * αb < 1) (v : E → ℝ) (hvm : Measurable v)
    (c : ℝ) (hc : 0 ≤ c) (hv : ∀ x, |v x| ≤ c * b x) (f : E → A) (hf : IsDecisionRuleOf M f)
    (hfix : ∀ x, M.r (x, f x) + M.β * ∫ x', v x' ∂(M.Q (x, f x)) = v x) (x : E) :
    Jinfpi M M.r (fun _ => f) x = (v x : EReal) := by
  unfold Jinfpi
  have heq : ∀ n, Jnpi M M.r (fun _ => f) n x = (jr M (fun _ => f) n x : EReal) := fun n =>
    (jr_props M b cr αb hb hαb n _ (fun _ => hf)).2.2 x
  simp_rw [heq]
  have hq0 : 0 ≤ M.β * αb := mul_nonneg M.hβ0.le hb.hαb
  have hlim : Tendsto (fun n => jr M (fun _ => f) n x) atTop (𝓝 (v x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hαb).mul_const c).mul_const (b x)
    simp only [zero_mul] at this
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]; exact jr_stat M b cr αb hb hαb v hvm c hc hv f hf hfix n x) this
  exact ((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq

end SD758Aux

open SD758Aux in
theorem solution {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]
    (M : MarkovDecisionModel E A) (b : E → ℝ) (cr αb : ℝ) (hb : IsBoundingFunction M b cr αb)
    (hb1 : ∀ x, 1 ≤ b x) (hαb : M.β * αb < 1)
    (p : Measure E) (hpb : ∫⁻ x, ENNReal.ofReal (b x) ∂p < ⊤)
    (IMs : Set (E → ℝ)) (hIM : IsClosedSubspaceOf b IMs) (hbIM : b ∈ IMs) (Δ : Set (E → A))
    (hT : ∀ v ∈ IMs, ∃ w ∈ IMs, T M (fun x => (v x : EReal)) = fun x => (w x : EReal))
    (hmax : ∀ v ∈ IMs, ∃ f ∈ Δ, IsMaximizerOf M (fun x => (v x : EReal)) f) :
    (∃ vstar ∈ ZP M IMs, (∀ x, Jinf M x = (vstar x : EReal)) ∧
        ((∫ x, vstar x ∂p : ℝ) : EReal) = valP M IMs p ∧
        valP M IMs p = erealIntegral p (Jinf M) ∧ valP M IMs p = valD M b IMs p) ∧
      (∃ μstar ∈ ZD M b IMs p, ((∫ xa, M.r xa ∂μstar : ℝ) : EReal) = valD M b IMs p ∧
        ∃ fstar : E → A, IsDecisionRuleOf M fstar ∧
          valD M b IMs p = erealIntegral p (Jinfpi M M.r fun _ => fstar) ∧
          IsPOptimal M p fun _ => fstar) := by
  obtain ⟨v, hvI, hvT⟩ := fixed_point M b cr αb hb hb1 hαb IMs hIM hT
  obtain ⟨hvm, c, hc, hvc⟩ := hIM.1 hvI
  obtain ⟨f, -, hfmax⟩ := hmax v hvI
  have hf := hfmax.1
  have hfix : ∀ x, M.r (x, f x) + M.β * ∫ x', v x' ∂(M.Q (x, f x)) = v x := by
    intro x
    have := congrFun hfmax.2 x
    rw [hvT, L_coe M b cr αb hb v hvm c hvc _ (hf.2 x)] at this
    exact EReal.coe_injective this
  have hsub : ∀ xa ∈ M.D, M.r xa + M.β * ∫ x', v x' ∂(M.Q xa) ≤ v xa.1 := by
    intro xa hxa
    have h1 : L M (fun x => (v x : EReal)) xa ≤ T M (fun x => (v x : EReal)) xa.1 :=
      le_iSup₂ (f := fun a (_ : a ∈ M.Dx xa.1) => L M (fun x => (v x : EReal)) (xa.1, a)) xa.2 hxa
    rw [hvT, L_coe M b cr αb hb v hvm c hvc _ hxa] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hvZP : v ∈ ZP M IMs := ⟨hvI, hsub⟩
  have hpol : IsPolicyOf M (fun _ => f) := fun _ => hf
  have hJstat : ∀ x, Jinfpi M M.r (fun _ => f) x = (v x : EReal) :=
    Jinfpi_stat M b cr αb hb hαb v hvm c hc hvc f hf hfix
  have hJinf : ∀ x, Jinf M x = (v x : EReal) := by
    intro x
    apply le_antisymm
    · exact iSup₂_le fun π hπ => Jinfpi_le M b cr αb hb hαb v hvm c hc hvc hsub π hπ x
    · rw [← hJstat x]
      exact le_iSup₂ (f := fun π (_ : π ∈ {π : ℕ → E → A | IsPolicyOf M π}) =>
        Jinfpi M M.r π x) (fun _ => f) hpol
  -- integrability of v w.r.t. p
  have hbIp : Integrable b p :=
    ⟨hb.hb_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hb.hb_nonneg)).2 hpb⟩
  have hvIp : Integrable v p := (hbIp.const_mul c).mono' hvm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hvc x)
  have hEv : erealIntegral p (fun x => (v x : EReal)) = ((∫ x, v x ∂p : ℝ) : EReal) :=
    ereal_int p v hvIp
  -- the dual solution
  set μs := BauerleRiederMDP.LPDuality.occupationMeasure M (fun _ => f) p with hμs
  have hocc := BauerleRiederMDP.LPDuality.occupationMeasure_mem_ZD M b cr αb hb hb1 hαb IMs hIM
    hbIM p hpb (fun _ => f) hpol
  have hμZD : μs ∈ ZD M b IMs p := hocc.2.2.2.2
  have hident := hμZD.2 v hvI
  have hgm : Measurable (fun xa : E × A => v xa.1 - M.β * ∫ x', v x' ∂(M.Q xa)) :=
    (hvm.comp measurable_fst).sub (measurable_const.mul
      hvm.stronglyMeasurable.integral_kernel.measurable)
  have hae : M.r =ᵐ[μs] fun xa => v xa.1 - M.β * ∫ x', v x' ∂(M.Q xa) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hS : MeasurableSet {xa : E × A | ¬ M.r xa = v xa.1 - M.β * ∫ x', v x' ∂(M.Q xa)} :=
      (measurableSet_eq_fun M.hr_meas hgm).compl
    rw [hμs]
    unfold BauerleRiederMDP.LPDuality.occupationMeasure
    rw [Measure.sum_apply _ hS]
    apply ENNReal.tsum_eq_zero.2
    intro k
    have hφ : Measurable (fun x : E => (x, (fun _ => f) k x)) := measurable_id.prodMk hf.1
    rw [Measure.smul_apply, Measure.map_apply hφ hS]
    have : (fun x : E => (x, (fun _ => f) k x)) ⁻¹'
        {xa : E × A | ¬ M.r xa = v xa.1 - M.β * ∫ x', v x' ∂(M.Q xa)} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have := hfix x; linarith
    simp [this]
  have hrv : ∫ xa, M.r xa ∂μs = ∫ x, v x ∂p := by
    rw [integral_congr_ae hae]; exact hident
  have hw := MDPFinance.LPDuality.theorem_7_5_6 M b cr αb hb hb1 hαb IMs hIM hbIM p hpb
  have hDP := hw.2.2.2.1
  have hDge : ((∫ x, v x ∂p : ℝ) : EReal) ≤ valD M b IMs p := by
    rw [← hrv]
    exact le_iSup₂ (f := fun μ (_ : μ ∈ ZD M b IMs p) => ((∫ xa, M.r xa ∂μ : ℝ) : EReal)) μs hμZD
  have hPle : valP M IMs p ≤ ((∫ x, v x ∂p : ℝ) : EReal) :=
    iInf₂_le (f := fun w (_ : w ∈ ZP M IMs) => ((∫ x, w x ∂p : ℝ) : EReal)) v hvZP
  have hPv : valP M IMs p = ((∫ x, v x ∂p : ℝ) : EReal) :=
    le_antisymm hPle (hDge.trans hDP)
  have hDv : valD M b IMs p = ((∫ x, v x ∂p : ℝ) : EReal) :=
    le_antisymm (hDP.trans hPle) hDge
  have hJinfF : Jinf M = fun x => (v x : EReal) := funext hJinf
  have hJstatF : Jinfpi M M.r (fun _ => f) = fun x => (v x : EReal) := funext hJstat
  refine ⟨⟨v, hvZP, hJinf, hPv.symm, ?_, ?_⟩, ⟨μs, hμZD, ?_, f, hf, ?_, hpol, ?_⟩⟩
  · rw [hJinfF, hEv, hPv]
  · rw [hPv, hDv]
  · rw [hrv, hDv]
  · rw [hJstatF, hEv, hDv]
  · intro π' hπ'
    rw [hJstatF]
    exact ereal_mono p _ _ fun x => Jinfpi_le M b cr αb hb hαb v hvm c hc hvc hsub π' hπ' x
