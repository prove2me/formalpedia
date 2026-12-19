-- Prove2me | solution 2 for DynThreshRD.limit_covariance_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:46:01.84511+00:00
-- url     : https://prove2.me/submissions/4add8900-dbe0-4777-9284-b51275d07429

import Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Finset DynThreshRD
open scoped ENNReal Topology

noncomputable section

private abbrev PathRD := ℕ → Obs
private abbrev DensityRD := (t : ℕ) → PHist t → ℝ → ℝ

private lemma st_meas (t : ℕ) : Measurable (fun ω => St ω t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

private lemma ret_meas (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) : Measurable (retFrom T γ R t) := by
  unfold retFrom
  apply Measurable.tsum
  intro j
  by_cases h : ((t+j : ℕ) : ℕ∞) ≤ T
  · simp only [if_pos h]
    apply Measurable.const_mul
    cases R with
    | Y => unfold Resp.at Yt; fun_prop
    | A =>
      unfold Resp.at At
      exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
        measurable_const measurable_const
  · simp only [if_neg h]; exact measurable_const

private lemma density_meas {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD}
    {Bf Bm : (t : ℕ) → PHist t → ℝ} (hf : IsRunningDensity M T f)
    (h6 : Assumption6 M T γ c f Bf Bm) (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
    Measurable (fun s => f t s c) := by
  obtain ⟨η, hη, _, _, he, _⟩ := h6
  let D := fun x : ℝ => fun s => ((M.kZ t s) (Set.Ioc (c : EReal) (x : EReal))).toReal / (x - c)
  refine measurable_of_tendsto_metrizable' (f := D) (𝓝[>] c) (fun x => ?_) (tendsto_pi_nhds.mpr ?_)
  · exact ((M.kZ t).measurable_coe measurableSet_Ioc).ennreal_toReal.div_const _
  intro s
  have hc := ((he t ht).2.2 s).1.1.continuousOn
  have hn : Set.Icc (c - η) (c + η) ∈ 𝓝 c := Icc_mem_nhds (by linarith) (by linarith)
  have hm : StronglyMeasurableAtFilter (f t s) (𝓝 c) :=
    ⟨_, hn, hc.aestronglyMeasurable measurableSet_Icc⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (a := c) IntervalIntegrable.refl hm
    (hc.continuousAt hn)
  refine (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE c)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with x hx hx'
  have hcx : c < x := hx
  have hsub : Set.Ioc c x ⊆ Set.Icc (c-η) (c+η) := fun z hz =>
    ⟨le_trans (by linarith) hz.1.le, hz.2.trans hx'.2⟩
  have hm' : AEStronglyMeasurable (f t s) (volume.restrict (Set.Ioc c x)) :=
    (hc.mono hsub).aestronglyMeasurable measurableSet_Ioc
  have heq := (hf t ht s).2 (Set.Ioc c x) measurableSet_Ioc
  rw [EReal.image_coe_Ioc] at heq
  unfold D
  rw [slope_def_field, intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_of_le hcx.le,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hf t ht s).1) hm', heq]

private def follow (M : Model) (c : ℝ) (t : ℕ) (a : Bool) (p : PathRD × ℝ) :=
  contLaw M c (t+1) (Fin.snoc (St p.1 t) ((c : EReal), a, p.2))

private lemma follow_meas (M : Model) (c : ℝ) (t : ℕ) (a : Bool) : Measurable (follow M c t a) := by
  refine (Kernel.measurable (Kernel.traj (X := fun _ => Obs) (trajKernel M c) (t+1))).comp ?_
  apply measurable_pi_lambda
  intro i
  by_cases h : i.1 = 0
  · simp only [liftHist, dif_pos h]; exact measurable_const
  · simp only [liftHist, dif_neg h]
    have hh (j : Fin (t+1)) : Measurable (fun p : PathRD × ℝ =>
        (Fin.snoc (St p.1 t) ((c : EReal), a, p.2) : PHist (t+1)) j) := by
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [Fin.snoc_last]; fun_prop
      · simp only [Fin.snoc_castSucc, St]; fun_prop
    exact hh _

private def forcedK (M : Model) (c : ℝ) (t : ℕ) (a : Bool) : Kernel PathRD PathRD :=
  ⟨fun ω => forcedLaw M c t (St ω t) c a, by
    refine Measure.measurable_of_measurable_coe _ (fun B hB => ?_)
    let k : Kernel PathRD ℝ := (M.kY t).comap (fun ω => (St ω t, (c : EReal), a))
      ((st_meas t).prodMk measurable_const)
    have hk : IsMarkovKernel k := by unfold k; infer_instance
    have hm : Measurable (fun p => follow M c t a p B) :=
      (Measure.measurable_coe hB).comp (follow_meas M c t a)
    have e : (fun ω => forcedLaw M c t (St ω t) c a B) = fun ω =>
        ∫⁻ y, follow M c t a (ω, y) B ∂k ω := by
      funext ω
      exact Measure.bind_apply hB ((follow_meas M c t a).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
    rw [e]
    exact hm.lintegral_kernel_prod_right' (κ := k)⟩

private instance forcedK_prob (M : Model) (c : ℝ) (t : ℕ) (a : Bool) : IsMarkovKernel (forcedK M c t a) := by
  constructor
  intro ω
  change IsProbabilityMeasure (forcedLaw M c t (St ω t) c a)
  unfold forcedLaw
  apply isProbabilityMeasure_bind
  · exact ((follow_meas M c t a).comp (measurable_const.prodMk measurable_id)).aemeasurable
  · exact ae_of_all _ fun _ => by unfold contLaw; infer_instance

private lemma action_limit {T : ℕ∞} {γ : ℝ} (hγ : DiscountOK T γ) :
    ∃ D : ℝ, ∀ t ω, |retFrom T γ .A t ω| ≤ D := by
  let b : ℕ → ℝ := fun j => if (j : ℕ∞) ≤ T then γ ^ j else 0
  have hb : Summable b := by
    by_cases h : T = ⊤
    · simpa only [b, h, if_pos le_top] using summable_geometric_of_lt_one hγ.1.le (hγ.2.2 h)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h
      apply summable_of_ne_finset_zero (s := range (m+1))
      intro j hj
      have h' : ¬j ≤ m := by simp only [mem_range] at hj; omega
      simp [b, ← hm, h']
  refine ⟨∑' j, b j, fun t ω => ?_⟩
  let g := fun j : ℕ => if ((t+j : ℕ) : ℕ∞) ≤ T then γ ^ j * At ω (t+j) else 0
  have hg (j : ℕ) : ‖g j‖ ≤ b j := by
    by_cases h : ((t+j : ℕ) : ℕ∞) ≤ T
    · have hj : (j : ℕ∞) ≤ T := (ENat.natCast_le_natCast.mpr (Nat.le_add_left _ _)).trans h
      simp only [g, b, if_pos h, if_pos hj, norm_mul, Real.norm_of_nonneg (pow_nonneg hγ.1.le _)]
      apply mul_le_of_le_one_right (pow_nonneg hγ.1.le _)
      unfold At; split <;> simp
    · simp only [g, if_neg h, norm_zero, b]
      split <;> [exact pow_nonneg hγ.1.le _; exact le_rfl]
  have hs := (hb.of_norm_bounded hg).norm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hg hb)

private lemma kernel_factor {K : ℝ → ℝ} (hK : Continuous K) : 0 ≤ xi2 K := by
  unfold xi2
  apply div_nonneg _ (sq_nonneg _)
  let a := kappa K 2
  let b := kappa K 1
  let p := fun (j : ℕ) (u : ℝ) => u ^ j * K u ^ 2
  have hp (j : ℕ) : Continuous (p j) := by unfold p; fun_prop
  have h0 : IntervalIntegrable (fun u => a^2 * p 0 u) volume 0 1 :=
    (continuous_const.mul (hp 0)).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun u => 2*b*a * p 1 u) volume 0 1 :=
    (continuous_const.mul (hp 1)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u => b^2 * p 2 u) volume 0 1 :=
    (continuous_const.mul (hp 2)).intervalIntegrable _ _
  have h : 0 ≤ ∫ u in (0:ℝ)..1, (a^2 * p 0 u - 2*b*a * p 1 u) + b^2 * p 2 u := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro u _
    unfold p
    exact (sq_nonneg ((a - b*u)*K u)).trans_eq (by ring)
  rw [intervalIntegral.integral_add (h0.sub h1) h2, intervalIntegral.integral_sub h0 h1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  exact h

private lemma mean_square {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {Y : X → ℝ} (hY : MemLp Y 2 μ) :
    μ.real Set.univ * ((∫ x, Y x ∂μ) / μ.real Set.univ)^2 ≤ ∫ x, (Y x)^2 ∂μ := by
  let m := (∫ x, Y x ∂μ) / μ.real Set.univ
  by_cases h : μ.real Set.univ = 0
  · rw [h, zero_mul]; exact integral_nonneg (fun _ => sq_nonneg _)
  have he : m * μ.real Set.univ = ∫ x, Y x ∂μ := div_mul_cancel₀ _ h
  have hi := (hY.integrable (by norm_num)).const_mul (2*m)
  have hp : (∫ x, 2*m * Y x - m^2 ∂μ) ≤ ∫ x, (Y x)^2 ∂μ := by
    apply integral_mono (hi.sub (integrable_const _)) hY.integrable_sq
    intro x; change 2*m * Y x - m^2 ≤ (Y x)^2; nlinarith [sq_nonneg (Y x - m)]
  rw [integral_sub hi (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, ← he] at hp
  change μ.real Set.univ * m ^ 2 ≤ _
  linarith

private lemma gram_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Y A : X → ℝ} (hY : MemLp Y 2 μ) (hA : MemLp A 2 μ) (x y : ℝ) :
    0 ≤ x^2 * (∫ w, Y w * Y w ∂μ) + 2*x*y * (∫ w, Y w * A w ∂μ) +
      y^2 * (∫ w, A w * A w ∂μ) := by
  have h1 : Integrable (fun w => x^2 * (Y w * Y w)) μ := (hY.integrable_mul hY).const_mul _
  have h2 : Integrable (fun w => 2*x*y * (Y w * A w)) μ := (hY.integrable_mul hA).const_mul _
  have h3 : Integrable (fun w => y^2 * (A w * A w)) μ := (hA.integrable_mul hA).const_mul _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h1 h2]
  erw [← integral_add (h1.add h2) h3]
  apply integral_nonneg
  intro w
  simp only [Pi.add_apply]
  exact (sq_nonneg (x * Y w + y * A w)).trans_eq (by ring)

private def penalty (τ : ℝ) : ℝ := 14 + 6*τ^2

private lemma residual_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (Y : X → ℝ) (hY : MemLp Y 2 μ) (m n τ : ℝ) (a : Bool) (W : ℝ)
    (hm : μ.real Set.univ * m^2 ≤ W) (hn : μ.real Set.univ * n^2 ≤ W)
    (hw : μ.real Set.univ ≤ W) (hy : (∫ x, Y x ^ 2 ∂μ) ≤ W) :
    (∫ x, (Y x - (m+n-τ)/2 - bval a * τ)^2 ∂μ) ≤ penalty τ * W := by
  have hh : (∫ x, (Y x - (m+n-τ)/2 - bval a * τ)^2 ∂μ) ≤
      ∫ x, 2 * Y x^2 + 6*(m^2+n^2+τ^2) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((hY.integrable_sq.const_mul 2).add (integrable_const _)) ?_
    filter_upwards with x
    let u := (m+n-τ)/2 + bval a * τ
    have hu : u^2 ≤ 3 * (m^2+n^2+τ^2) := by
      cases a <;> norm_num [u, bval] <;>
        nlinarith [sq_nonneg (m-n), sq_nonneg (m-τ), sq_nonneg (m+τ),
          sq_nonneg (n-τ), sq_nonneg (n+τ), sq_nonneg m, sq_nonneg n, sq_nonneg τ]
    change (Y x - (m+n-τ)/2 - bval a * τ)^2 ≤ 2 * Y x^2 + 6*(m^2+n^2+τ^2)
    rw [sub_sub]
    change (Y x - u)^2 ≤ _
    nlinarith [sq_nonneg (Y x + u)]
  rw [integral_add (hY.integrable_sq.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at hh
  unfold penalty
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg τ)]

private def entry (M : Model) (T : ℕ∞) (γ c : ℝ) (f : DensityRD) (t : ℕ) (a : Bool)
    (G H : Resp) : ℝ :=
  ∫ ω, condCross M T γ c f G H t (St ω t) a * f t (St ω t) c ∂law M c

private lemma joint_control {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD} (t : ℕ)
    (hf : Measurable (fun ω => f t (St ω t) c)) (hf0 : ∀ ω, 0 ≤ f t (St ω t) c)
    {W : PathRD → ℝ} (hw : Integrable W (law M c))
    (hdom : ∀ᵐ ω ∂law M c, f t (St ω t) c ≤ W ω ∧ ∀ a R,
      ENNReal.ofReal (f t (St ω t) c) * m2 M T γ c R t (St ω t) c a ≤ ENNReal.ofReal (W ω))
    (a : Bool) :
    (∀ G H, |entry M T γ c f t a G H| ≤
      (penalty (tauR M T γ c f G) + penalty (tauR M T γ c f H)) * ∫ ω, W ω ∂law M c) ∧
    (∀ x y : ℝ, 0 ≤ x^2 * entry M T γ c f t a .Y .Y +
      2*x*y * entry M T γ c f t a .Y .A + y^2 * entry M T γ c f t a .A .A) := by
  let μ := law M c
  let w := fun ω => f t (St ω t) c
  let ρ := μ.withDensity (fun ω => ENNReal.ofReal (w ω))
  have hi : Integrable w μ := hw.mono_nonneg hf.aestronglyMeasurable (ae_of_all _ hf0)
    (hdom.mono fun _ h => h.1)
  have hρ : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hi.2
  let P := fun b => ρ ⊗ₘ forcedK M c t b
  have hp (b) : IsFiniteMeasure (P b) := by unfold P; infer_instance
  let Y := fun R (p : PathRD × PathRD) => retFrom T γ R t p.2
  let B := ∫ ω, W ω ∂μ
  have hB : 0 ≤ᵐ[μ] W := hdom.mono fun ω h => (hf0 ω).trans h.1
  have hmass (b) : (P b).real Set.univ = ∫ ω, w ω ∂μ := by
    unfold P ρ
    rw [measureReal_def, Measure.compProd_apply_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hi.1]
  have bound (b R) : MemLp (Y R) 2 (P b) ∧ (∫ p, Y R p ^ 2 ∂P b) ≤ B := by
    have hmeas : Measurable (Y R) := (ret_meas T γ R t).comp measurable_snd
    have hm := (hmeas.pow_const 2).ennreal_ofReal
    have hl : (∫⁻ p, ENNReal.ofReal (Y R p ^ 2) ∂P b) ≤ ENNReal.ofReal B := by
      have hiw : ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ ≠ ∞ :=
        ne_of_lt ((lintegral_ofReal_le_lintegral_enorm W).trans_lt (hasFiniteIntegral_iff_enorm.mp hw.2))
      have eq : ENNReal.ofReal B = ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ := by
        unfold B
        rw [integral_eq_lintegral_of_nonneg_ae hB hw.1, ENNReal.ofReal_toReal hiw]
      rw [eq, Measure.lintegral_compProd hm, lintegral_withDensity_eq_lintegral_mul _
        hf.ennreal_ofReal (hm.lintegral_kernel_prod_right' (κ := forcedK M c t b))]
      exact lintegral_mono_ae (hdom.mono fun _ h => h.2 b R)
    constructor
    · refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
        ⟨(hmeas.pow_const 2).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
      simp_rw [fun p => Real.enorm_of_nonneg (sq_nonneg (Y R p))]
      exact hl.trans_lt ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg (Y R p))
        (hmeas.pow_const 2).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae hB) hl
  have integrate (b) (F : PathRD → ℝ) (hF : Integrable (fun p : PathRD × PathRD => F p.2) (P b)) :
      (∫ p, F p.2 ∂P b) = ∫ ω, (∫ z, F z ∂forcedLaw M c t (St ω t) c b) * w ω ∂μ := by
    rw [Measure.integral_compProd hF, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with ω
    rw [ENNReal.toReal_ofReal (hf0 ω), smul_eq_mul, mul_comm]
    rfl
  have hmeans (R b) : (P a).real Set.univ * (mta M T γ c f R t b)^2 ≤ B := by
    have e : mta M T γ c f R t b = (∫ p, Y R p ∂P b) / (P b).real Set.univ := by
      unfold Y
      rw [integrate b _ ((bound b R).1.integrable (by norm_num)), hmass]
      rfl
    rw [e, hmass a, ← hmass b]
    exact (mean_square (P b) (bound b R).1).trans (bound b R).2
  let r := fun R (z : PathRD) => retFrom T γ R t z - alphaR M T γ c f R t - bval a * tauR M T γ c f R
  let Z := fun R (p : PathRD × PathRD) => r R p.2
  have hz (R) : MemLp (Z R) 2 (P a) :=
    ((bound a R).1.sub (memLp_const _)).sub (memLp_const _)
  have hzB (R) : (∫ p, Z R p ^ 2 ∂P a) ≤ penalty (tauR M T γ c f R) * B := by
    have hw' : (P a).real Set.univ ≤ B := by
      rw [hmass]; exact integral_mono_ae hi hw (hdom.mono fun _ h => h.1)
    exact residual_bound (P a) (Y R) (bound a R).1 _ _ _ a B (hmeans R true) (hmeans R false)
      hw' (bound a R).2
  have ez (G H) : entry M T γ c f t a G H = ∫ p, Z G p * Z H p ∂P a :=
    (integrate a (fun z => r G z * r H z) ((hz G).integrable_mul (hz H))).symm
  constructor
  · intro G H
    rw [ez, ← Real.norm_eq_abs, add_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono ((hz G).integrable_mul (hz H)).norm
      ((hz G).integrable_sq.add (hz H).integrable_sq) ?_).trans ?_
    · intro p
      change ‖Z G p * Z H p‖ ≤ Z G p ^ 2 + Z H p ^ 2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (Z G p - Z H p), sq_nonneg (Z G p + Z H p),
        sq_nonneg (Z G p), sq_nonneg (Z H p)]
    · erw [integral_add (hz G).integrable_sq (hz H).integrable_sq]
      exact add_le_add (hzB G) (hzB H)
  · intro x y
    rw [ez, ez, ez]
    exact gram_pair (hz .Y) (hz .A) x y

private def summand (M : Model) (T : ℕ∞) (γ c : ℝ) (f : DensityRD) (G H : Resp) (t : ℕ) : ℝ :=
  if (t : ℕ∞) ≤ T then (γ^2)^t * ∑ a, entry M T γ c f t a G H else 0

private lemma series_control {M : Model} {T : ℕ∞} {γ c : ℝ} {f : DensityRD} {K : ℝ → ℝ}
    (hγ : DiscountOK T γ) (hf : IsRunningDensity M T f) (h56 : Assumptions56 M T γ c f K) :
    (∀ G H, Summable (summand M T γ c f G H)) ∧
    (∀ t (x y : ℝ), 0 ≤ x^2 * summand M T γ c f .Y .Y t +
      2*x*y * summand M T γ c f .Y .A t + y^2 * summand M T γ c f .A .A t) := by
  obtain ⟨η, Bf, Bm, h5, h6⟩ := h56
  obtain ⟨D, hD⟩ := action_limit hγ
  let μ := law M c
  let W := fun t ω => Bm t (St ω t) * Bf t (St ω t)
  let e := fun (t : ℕ) ω => if (t : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ t * W t ω) else 0
  have hm (t : ℕ) (ht : (t : ℕ∞) ≤ T) : Measurable (W t) := by
    obtain ⟨a, b, _⟩ := h5.2.2.2.1 t ht
    exact (b.comp (st_meas t)).mul (a.comp (st_meas t))
  have he (t) : Measurable (e t) := by
    by_cases ht : (t : ℕ∞) ≤ T
    · simp only [e, if_pos ht]; exact ((hm t ht).const_mul _).ennreal_ofReal
    · simp only [e, if_neg ht]; exact measurable_const
  have hs : (∑' t, ∫⁻ ω, e t ω ∂μ) < ∞ := by
    rw [← lintegral_tsum (fun t => (he t).aemeasurable)]
    simpa only [e, W, μ, mul_assoc] using h5.2.2.2.2.1
  have hp (t : ℕ) (ht : (t : ℕ∞) ≤ T) :
      (∫⁻ ω, e t ω ∂μ) = ENNReal.ofReal (γ ^ t) * ∫⁻ ω, ENNReal.ofReal (W t ω) ∂μ := by
    simp only [e, if_pos ht, ENNReal.ofReal_mul (pow_nonneg hγ.1.le t)]
    exact lintegral_const_mul _ (hm t ht).ennreal_ofReal
  have hw0 (t : ℕ) (ht : (t : ℕ∞) ≤ T) : ∀ᵐ ω ∂μ, 0 ≤ W t ω := by
    filter_upwards [(h5.2.2.2.1 t ht).2.2] with ω h
    exact mul_nonneg (zero_le_one.trans h.1) ((zero_le_one.trans (le_max_right _ _)).trans
      (h.2 c (by simpa using h5.2.2.1.le)).1)
  have hi (t : ℕ) (ht : (t : ℕ∞) ≤ T) : Integrable (W t) μ := by
    have h : (∫⁻ ω, e t ω ∂μ) < ∞ := (ENNReal.le_tsum t).trans_lt hs
    rw [hp t ht] at h
    have hn : (∫⁻ ω, ENNReal.ofReal (W t ω) ∂μ) < ∞ := by
      by_contra! htop
      rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hγ.1 _))] at h
      exact lt_irrefl _ h
    refine ⟨(hm t ht).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    exact lt_of_eq_of_lt (lintegral_congr_ae ((hw0 t ht).mono fun _ h => Real.enorm_of_nonneg h)) hn
  let L := 1 + D^2
  have hL : 1 ≤ L := by unfold L; linarith [sq_nonneg D]
  have hj (t : ℕ) (ht : (t : ℕ∞) ≤ T) (a : Bool) := by
    have hfm : Measurable (fun ω => f t (St ω t) c) := (density_meas hf h6 t ht).comp (st_meas t)
    have hf0 (ω) := (hf t ht (St ω t)).1 c
    have hd : ∀ᵐ ω ∂μ, f t (St ω t) c ≤ L * W t ω ∧ ∀ b R,
        ENNReal.ofReal (f t (St ω t) c) * m2 M T γ c R t (St ω t) c b ≤
        ENNReal.ofReal (L * W t ω) := by
      filter_upwards [(h5.2.2.2.1 t ht).2.2] with ω hω
      have h := hω.2 c (by simpa using h5.2.2.1.le)
      have hB : f t (St ω t) c ≤ Bf t (St ω t) := (le_max_left _ _).trans h.1
      have hb0 := (hf0 ω).trans hB
      have hm0 := zero_le_one.trans hω.1
      have hL0 := zero_le_one.trans hL
      have hprod : f t (St ω t) c ≤ W t ω :=
        hB.trans (le_mul_of_one_le_left hb0 hω.1)
      refine ⟨hprod.trans (le_mul_of_one_le_left ((hf0 ω).trans hprod) hL), ?_⟩
      intro b R
      have hr : m2 M T γ c R t (St ω t) c b ≤ ENNReal.ofReal (L * Bm t (St ω t)) := by
        cases R with
        | Y => exact (h.2 b).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hm0 hL))
        | A =>
          have hi' : IsProbabilityMeasure (forcedLaw M c t (St ω t) c b) :=
            inferInstanceAs (IsProbabilityMeasure (forcedK M c t b ω))
          unfold m2
          refine (lintegral_mono (g := fun _ => ENNReal.ofReal (L * Bm t (St ω t))) ?_).trans_eq ?_
          · intro z
            apply ENNReal.ofReal_le_ofReal
            have hs' := sq_le_sq.mpr ((hD t z).trans (le_abs_self _))
            exact hs'.trans ((show D^2 ≤ L by unfold L; linarith).trans (le_mul_of_one_le_right hL0 hω.1))
          · simp
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) hr).trans_eq ?_
      rw [← ENNReal.ofReal_mul hb0, show Bf t (St ω t) * (L * Bm t (St ω t)) = L * W t ω by unfold W; ring]
    exact joint_control t hfm hf0 ((hi t ht).const_mul L) hd a
  constructor
  · intro G H
    let C := penalty (tauR M T γ c f G) + penalty (tauR M T γ c f H)
    have hc : 0 ≤ C := by unfold C penalty; positivity
    apply ((ENNReal.summable_toReal hs.ne).mul_left (2*C*L)).of_norm_bounded
    intro t
    by_cases ht : (t : ℕ∞) ≤ T
    · have hm' : 0 ≤ ∫ ω, W t ω ∂μ := integral_nonneg_of_ae (hw0 t ht)
      have hpow : (γ^2)^t ≤ γ^t := pow_le_pow_left₀ (sq_nonneg _)
        (by nlinarith [hγ.1, hγ.2.1] : γ^2 ≤ γ) _
      have hrow (a) : |entry M T γ c f t a G H| ≤ C * (L * ∫ ω, W t ω ∂μ) := by
        rw [← integral_const_mul L]
        exact (hj t ht a).1 G H
      rw [summand, if_pos ht, Fintype.sum_bool, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg (sq_nonneg _) _), hp t ht, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hγ.1.le _),
        ← integral_eq_lintegral_of_nonneg_ae (hw0 t ht) (hi t ht).1]
      have hh := (abs_add_le _ _).trans (add_le_add (hrow true) (hrow false))
      exact (mul_le_mul hpow hh (abs_nonneg _) (pow_nonneg hγ.1.le _)).trans_eq (by ring)
    · simp only [summand, e, if_neg ht, norm_zero, lintegral_zero, ENNReal.toReal_zero, mul_zero, le_refl]
  · intro t x y
    by_cases ht : (t : ℕ∞) ≤ T
    · simp only [summand, if_pos ht, Fintype.sum_bool]
      have h := add_nonneg ((hj t ht true).2 x y) ((hj t ht false).2 x y)
      exact (mul_nonneg (pow_nonneg (sq_nonneg γ) t) h).trans_eq (by ring)
    · simp [summand, ht]

theorem solution (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    (!![VGH M T γ c f K .Y .Y, VGH M T γ c f K .Y .A;
         VGH M T γ c f K .Y .A, VGH M T γ c f K .A .A] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hpop := hcond.1.1
  have h56 := hpop.2.2.2.1
  obtain ⟨hs, hp⟩ := series_control hpop.1 hpop.2.1.1 h56
  obtain ⟨_, _, _, h5, _⟩ := h56
  have hc := div_nonneg (kernel_factor h5.1.1) (sq_nonneg (Fdens M T γ c f c))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro v
    let x := v 0
    let y := v 1
    have hh := (((hs .Y .Y).hasSum.mul_left (x^2)).add
      ((hs .Y .A).hasSum.mul_left (2*x*y))).add ((hs .A .A).hasSum.mul_left (y^2))
    have hn := hh.nonneg (fun t => hp t x y)
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    convert mul_nonneg hc hn using 1
    simp only [VGH, dsum, summand, entry, x, y]
    ring
