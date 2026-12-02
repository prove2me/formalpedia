-- Prove2me | solution 1 for QueueBandit.QUCB.lemma_11L
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:57:58.328309+00:00
-- url     : https://prove2.me/submissions/08097c35-82c1-4b19-a4a2-ac7998ecf979

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1
import Definitions.hex_4a.hex_25.Def_QueueBandit_QUCB_E1late
import Theorems.hex_04.hex_4d.Thm_QueueBandit_QUCB_lemma_11L_hoeffding
import Theorems.hex_a3.hex_e2.Thm_QueueBandit_QUCB_lemma_11L_counts

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-! ### The initial law has mass at most one -/

theorem rho_nonneg (I : Instance U K) (u : Fin U) : 0 ≤ I.rho u := by
  have h1 := I.lam_nonneg u
  have h2 := I.lam_le_one u
  have h3 := I.mu_le_one u (I.kstar u)
  have h4 := I.stable u
  unfold Instance.rho Instance.muStar
  apply div_nonneg
  · exact mul_nonneg h1 (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)

theorem rho_le_one (I : Instance U K) (u : Fin U) : I.rho u ≤ 1 := by
  have h1 := I.lam_nonneg u
  have h3 := I.mu_le_one u (I.kstar u)
  have h4 := I.stable u
  unfold Instance.rho Instance.muStar
  have hpos : 0 < (1 - I.lam u) * I.mu u (I.kstar u) := mul_pos (by linarith) (by linarith)
  rw [div_le_one hpos]
  nlinarith

theorem geom_partial (r : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 - r) * r ^ n = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem initLaw_univ_le (I : Instance U K) : I.initLaw Set.univ ≤ 1 := by
  classical
  rw [Instance.initLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let N : ℕ := F.sup (fun q => Finset.univ.sup q) + 1
  have hsub : F ⊆ Fintype.piFinset (fun _ : Fin U => Finset.range N) := by
    intro q hq
    rw [Fintype.mem_piFinset]
    intro u
    rw [Finset.mem_range]
    have h1 : q u ≤ Finset.univ.sup q := Finset.le_sup (f := q) (Finset.mem_univ u)
    have h2 : Finset.univ.sup q ≤ F.sup (fun q => Finset.univ.sup q) :=
      Finset.le_sup (f := fun q => Finset.univ.sup q) hq
    omega
  have hnn : ∀ q : Fin U → ℕ, 0 ≤ ∏ u, (1 - I.rho u) * I.rho u ^ q u := by
    intro q
    exact Finset.prod_nonneg fun u _ =>
      mul_nonneg (by linarith [rho_le_one I u]) (pow_nonneg (rho_nonneg I u) _)
  calc ∑ q ∈ F, ENNReal.ofReal (∏ u, (1 - I.rho u) * I.rho u ^ q u)
      ≤ ∑ q ∈ Fintype.piFinset (fun _ : Fin U => Finset.range N),
          ENNReal.ofReal (∏ u, (1 - I.rho u) * I.rho u ^ q u) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ENNReal.ofReal (∑ q ∈ Fintype.piFinset (fun _ : Fin U => Finset.range N),
          ∏ u, (1 - I.rho u) * I.rho u ^ q u) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => hnn q)]
    _ = ENNReal.ofReal (∏ u : Fin U, ∑ n ∈ Finset.range N, (1 - I.rho u) * I.rho u ^ n) := by
        rw [Finset.prod_univ_sum]
    _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        apply Finset.prod_le_one
        · intro u _
          exact Finset.sum_nonneg fun n _ =>
            mul_nonneg (by linarith [rho_le_one I u]) (pow_nonneg (rho_nonneg I u) _)
        · intro u _
          rw [geom_partial]
          linarith [pow_nonneg (rho_nonneg I u) N]
    _ = 1 := ENNReal.ofReal_one

/-! ### The seed measure -/

theorem uniformFin_univ (hK : 1 ≤ K) : uniformFin K Set.univ = 1 := by
  simp only [uniformFin, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  simp only [ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : K ≠ 0)) (ENNReal.natCast_ne_top K)

instance uniformFin_prob (K : ℕ) [NeZero K] : IsProbabilityMeasure (uniformFin K) :=
  ⟨uniformFin_univ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne K))⟩

instance seedLaw_prob [NeZero K] : IsProbabilityMeasure (seedLaw U K) := by
  unfold seedLaw; infer_instance

/-- The law of the whole seed sequence. -/
noncomputable abbrev μs (U K : ℕ) : Measure (ℕ → Seed U K) :=
  Measure.infinitePi fun _ : ℕ => seedLaw U K

/-- An event that only depends on the seeds has `I.P`-probability at most its seed probability. -/
theorem P_le_seed [NeZero K] (I : Instance U K) (T : Set (ℕ → Seed U K)) :
    I.P {ω : Ω U K | ω.2 ∈ T} ≤ μs U K T := by
  have hset : {ω : Ω U K | ω.2 ∈ T} = Set.univ ×ˢ T := by ext ω; simp
  rw [hset, Instance.P, Measure.prod_prod]
  calc I.initLaw Set.univ * μs U K T ≤ 1 * μs U K T := by
        gcongr; exact initLaw_univ_le I
    _ = μs U K T := one_mul _

instance P_finite [NeZero K] (I : Instance U K) : IsFiniteMeasure I.P := by
  constructor
  rw [Instance.P, ← Set.univ_prod_univ, Measure.prod_prod]
  calc I.initLaw Set.univ * (Measure.infinitePi fun _ : ℕ => seedLaw U K) Set.univ
      ≤ 1 * 1 := by
        gcongr
        · exact initLaw_univ_le I
        · exact prob_le_one
    _ < ⊤ := by simp

theorem P_real_le_seed [NeZero K] (I : Instance U K) (T : Set (ℕ → Seed U K)) :
    I.P.real {ω : Ω U K | ω.2 ∈ T} ≤ (μs U K).real T := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (P_le_seed I T)

/-! ### Bernoulli coordinates of one seed -/

/-- The arrival indicator of queue `u` read from one seed. -/
noncomputable def aS (I : Instance U K) (u : Fin U) (s : Seed U K) : ℝ :=
  if ((s.1 u : unitInterval) : ℝ) ≤ I.lam u then 1 else 0

/-- The service indicator of link `(u, k)` read from one seed. -/
noncomputable def rS (I : Instance U K) (u : Fin U) (k : Fin K) (s : Seed U K) : ℝ :=
  if ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k then 1 else 0

theorem A_eq (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K) :
    (I.A u l ω : ℝ) = aS I u (ω.2 l) := by
  unfold Instance.A aS; split_ifs <;> simp

theorem R_eq (I : Instance U K) (u : Fin U) (k : Fin K) (l : ℕ) (ω : Ω U K) :
    (I.R u k l ω : ℝ) = rS I u k (ω.2 l) := by
  unfold Instance.R rS; split_ifs <;> simp

theorem meas_aS (I : Instance U K) (u : Fin U) : Measurable (aS I u) := by
  unfold aS
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply u).comp measurable_fst))
    measurable_const

theorem meas_rS (I : Instance U K) (u : Fin U) (k : Fin K) : Measurable (rS I u k) := by
  unfold rS
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_subtype_coe.comp
    ((measurable_pi_apply (u, k)).comp (measurable_fst.comp measurable_snd))) measurable_const

theorem volume_le (p : ℝ) (_h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (volume : Measure unitInterval) {y | (y : ℝ) ≤ p} = ENNReal.ofReal p := by
  rw [unitInterval.volume_apply]
  have : Subtype.val '' {y : unitInterval | (y : ℝ) ≤ p} = Set.Icc 0 p := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩
    · rintro ⟨hx0, hxp⟩; exact ⟨⟨x, hx0, hxp.trans h1⟩, hxp, rfl⟩
  rw [this, Real.volume_Icc, sub_zero]

theorem pi_coord {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (S : Set unitInterval) :
    (Measure.pi fun _ : ι => (volume : Measure unitInterval)) {x | x i ∈ S} = volume S := by
  have : {x : ι → unitInterval | x i ∈ S} =
      Set.pi Set.univ (fun j => if j = i then S else Set.univ) := by
    ext x; simp
  rw [this, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem seed_arrival_prob [NeZero K] (I : Instance U K) (u : Fin U) :
    seedLaw U K {s | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u} = ENNReal.ofReal (I.lam u) := by
  classical
  have : {s : Seed U K | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u} =
      {x : Fin U → unitInterval | x u ∈ {y : unitInterval | (y : ℝ) ≤ I.lam u}} ×ˢ Set.univ := by
    ext s; simp
  rw [this, seedLaw, Measure.prod_prod, measure_univ, mul_one, pi_coord,
    volume_le _ (I.lam_nonneg u) (I.lam_le_one u)]

theorem seed_service_prob [NeZero K] (I : Instance U K) (u : Fin U) (k : Fin K) :
    seedLaw U K {s | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k} =
      ENNReal.ofReal (I.mu u k) := by
  classical
  have : {s : Seed U K | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k} =
      Set.univ ×ˢ ({x : Fin U × Fin K → unitInterval |
        x (u, k) ∈ {y : unitInterval | (y : ℝ) ≤ I.mu u k}} ×ˢ Set.univ) := by
    ext s; simp
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul,
    mul_one, pi_coord, volume_le _ (I.mu_nonneg u k) (I.mu_le_one u k)]

theorem integral_aS [NeZero K] (I : Instance U K) (u : Fin U) :
    ∫ s, aS I u s ∂(seedLaw U K) = I.lam u := by
  have hm : MeasurableSet {s : Seed U K | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u} :=
    measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply u).comp measurable_fst))
      measurable_const
  have : aS I u = {s : Seed U K | ((s.1 u : unitInterval) : ℝ) ≤ I.lam u}.indicator 1 := by
    funext s; unfold aS; split_ifs with h
    · rw [Set.indicator_of_mem (show s ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show s ∉ _ from h)]
  rw [this, integral_indicator_one hm, measureReal_def, seed_arrival_prob,
    ENNReal.toReal_ofReal (I.lam_nonneg u)]

theorem integral_rS [NeZero K] (I : Instance U K) (u : Fin U) (k : Fin K) :
    ∫ s, rS I u k s ∂(seedLaw U K) = I.mu u k := by
  have hm : MeasurableSet {s : Seed U K | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k} :=
    measurableSet_le (measurable_subtype_coe.comp
      ((measurable_pi_apply (u, k)).comp (measurable_fst.comp measurable_snd))) measurable_const
  have : rS I u k = {s : Seed U K | ((s.2.1 (u, k) : unitInterval) : ℝ) ≤ I.mu u k}.indicator 1 := by
    funext s; unfold rS; split_ifs with h
    · rw [Set.indicator_of_mem (show s ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show s ∉ _ from h)]
  rw [this, integral_indicator_one hm, measureReal_def, seed_service_prob,
    ENNReal.toReal_ofReal (I.mu_nonneg u k)]

theorem aS_mem (I : Instance U K) (u : Fin U) (s : Seed U K) : aS I u s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold aS; split_ifs <;> simp

theorem rS_mem (I : Instance U K) (u : Fin U) (k : Fin K) (s : Seed U K) :
    rS I u k s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rS; split_ifs <;> simp

/-! ### Hoeffding for a function of one seed, summed over a finite set of slots -/

theorem integral_coord [NeZero K] (g : Seed U K → ℝ) (hg : Measurable g) (l : ℕ) :
    ∫ x, g (x l) ∂(μs U K) = ∫ s, g s ∂(seedLaw U K) := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => seedLaw U K) l)
  rw [← h.map_eq, integral_map (measurable_pi_apply l).aemeasurable hg.aestronglyMeasurable]

/-- Hoeffding's inequality for `∑_{l ∈ S} g(seed l)` with `g` valued in `[a, a + 2]`. -/
theorem hoeffding_seed [NeZero K] (g : Seed U K → ℝ) (hg : Measurable g) (a : ℝ)
    (hga : ∀ s, g s ∈ Set.Icc a (a + 2)) (S : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (μs U K).real {y | x ≤ ∑ l ∈ S, (g (y l) - ∫ s, g s ∂(seedLaw U K))} ≤
      Real.exp (-x ^ 2 / (2 * S.card)) := by
  set m := ∫ s, g s ∂(seedLaw U K)
  have hind : iIndepFun (fun (l : ℕ) (y : ℕ → Seed U K) => (fun s => g s - m) (y l)) (μs U K) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw U K) (X := fun _ s => g s - m)
      (fun _ => hg.sub_const m)
  have hsub : ∀ l ∈ S, HasSubgaussianMGF (fun y : ℕ → Seed U K => g (y l) - m) 1 (μs U K) := by
    intro l _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μs U K) (X := fun y => g (y l)) (a := a)
      (b := a + 2) (hg.comp (measurable_pi_apply l)).aemeasurable
      (Filter.Eventually.of_forall fun y => hga (y l))
    rw [integral_coord g hg l] at h
    have hc : ((‖a + 2 - a‖₊ / 2) ^ 2 : NNReal) = 1 := by
      have : a + 2 - a = 2 := by ring
      rw [this]
      ext
      simp
    rw [hc] at h
    exact h
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => 1) (s := S) hsub hx
  simpa using h

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

theorem meas_seed (t : ℕ) : Measurable fun ω : Ω U K => ω.2 t :=
  (measurable_pi_apply t).comp measurable_snd

theorem meas_A (I : Instance U K) (u : Fin U) (t : ℕ) : Measurable (I.A u t) := by
  unfold Instance.A
  refine Measurable.ite ?_ measurable_const measurable_const
  have : Measurable fun ω : Ω U K => (((ω.2 t).1 u : unitInterval) : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply u).comp (measurable_fst.comp (meas_seed t)))
  exact measurableSet_le this measurable_const

theorem meas_R (I : Instance U K) (u : Fin U) (k : Fin K) (t : ℕ) : Measurable (I.R u k t) := by
  unfold Instance.R
  refine Measurable.ite ?_ measurable_const measurable_const
  have : Measurable fun ω : Ω U K => (((ω.2 t).2.1 (u, k) : unitInterval) : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply (u, k)).comp
      (measurable_fst.comp (measurable_snd.comp (meas_seed t))))
  exact measurableSet_le this measurable_const

theorem meas_Qstar (I : Instance U K) (u : Fin U) (t : ℕ) :
    Measurable (I.Qstar u t) := by
  induction t with
  | zero => exact (measurable_pi_apply u).comp measurable_fst
  | succ t ih =>
    show Measurable fun ω => I.Qstar u t ω + I.A u (t + 1) ω - I.R u (I.kstar u) (t + 1) ω
    exact (ih.add (meas_A I u _)).sub (meas_R I u _ _)

/-- `Q*_u(l)` only depends on `Q(0)` and the seeds of slots `≤ l`. -/
theorem Qstar_congr (I : Instance U K) (u : Fin U) (l : ℕ) (ω ω' : Ω U K) (h1 : ω.1 = ω'.1)
    (h2 : ∀ i ≤ l, ω.2 i = ω'.2 i) : I.Qstar u l ω = I.Qstar u l ω' := by
  induction l with
  | zero => simp [Instance.Qstar, h1]
  | succ l ih =>
    show I.Qstar u l ω + I.A u (l + 1) ω - I.R u (I.kstar u) (l + 1) ω =
      I.Qstar u l ω' + I.A u (l + 1) ω' - I.R u (I.kstar u) (l + 1) ω'
    rw [ih (fun i hi => h2 i (by omega))]
    unfold Instance.A Instance.R
    rw [h2 (l + 1) le_rfl]

/-! ### Seed cells -/

/-- Arrival without service on the optimal link. -/
def cellUp (I : Instance U K) (u : Fin U) : Set (Seed U K) :=
  {z | ((z.1 u : unitInterval) : ℝ) ≤ I.lam u ∧ I.muStar u < ((z.2.1 (u, I.kstar u) : unitInterval) : ℝ)}

/-- Service on the optimal link without arrival. -/
def cellDown (I : Instance U K) (u : Fin U) : Set (Seed U K) :=
  {z | I.lam u < ((z.1 u : unitInterval) : ℝ) ∧ ((z.2.1 (u, I.kstar u) : unitInterval) : ℝ) ≤ I.muStar u}

theorem meas_zu (u : Fin U) : Measurable fun z : Seed U K => ((z.1 u : unitInterval) : ℝ) :=
  measurable_subtype_coe.comp ((measurable_pi_apply u).comp measurable_fst)

theorem meas_zr (p : Fin U × Fin K) :
    Measurable fun z : Seed U K => ((z.2.1 p : unitInterval) : ℝ) :=
  measurable_subtype_coe.comp ((measurable_pi_apply p).comp (measurable_fst.comp measurable_snd))

theorem meas_cellUp (I : Instance U K) (u : Fin U) : MeasurableSet (cellUp I u) :=
  (measurableSet_le (meas_zu u) measurable_const).inter
    (measurableSet_lt measurable_const (meas_zr _))

theorem meas_cellDown (I : Instance U K) (u : Fin U) : MeasurableSet (cellDown I u) :=
  (measurableSet_lt measurable_const (meas_zu u)).inter
    (measurableSet_le (meas_zr _) measurable_const)

theorem volume_gt (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (volume : Measure unitInterval) {y | p < (y : ℝ)} = ENNReal.ofReal (1 - p) := by
  have hc : {y : unitInterval | p < (y : ℝ)} = {y : unitInterval | (y : ℝ) ≤ p}ᶜ := by
    ext y; simp
  rw [hc, measure_compl (measurableSet_le measurable_subtype_coe measurable_const)
    (measure_ne_top _ _), measure_univ, volume_le p h0 h1, ENNReal.ofReal_sub _ h0,
    ENNReal.ofReal_one]

theorem muStar_mem (I : Instance U K) (u : Fin U) : 0 ≤ I.muStar u ∧ I.muStar u ≤ 1 :=
  ⟨I.mu_nonneg _ _, I.mu_le_one _ _⟩

theorem prob_cellUp [NeZero K] (I : Instance U K) (u : Fin U) :
    seedLaw U K (cellUp I u) = ENNReal.ofReal (I.lam u * (1 - I.muStar u)) := by
  classical
  have : cellUp I u = {x : Fin U → unitInterval | x u ∈ {y : unitInterval | (y : ℝ) ≤ I.lam u}} ×ˢ
      ({x : Fin U × Fin K → unitInterval | x (u, I.kstar u) ∈
        {y : unitInterval | I.muStar u < (y : ℝ)}} ×ˢ Set.univ) := by
    ext z; simp [cellUp]
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, pi_coord,
    pi_coord, volume_le _ (I.lam_nonneg u) (I.lam_le_one u),
    volume_gt _ (muStar_mem I u).1 (muStar_mem I u).2,
    ← ENNReal.ofReal_mul (I.lam_nonneg u)]

theorem prob_cellDown [NeZero K] (I : Instance U K) (u : Fin U) :
    seedLaw U K (cellDown I u) = ENNReal.ofReal ((1 - I.lam u) * I.muStar u) := by
  classical
  have : cellDown I u = {x : Fin U → unitInterval | x u ∈ {y : unitInterval | I.lam u < (y : ℝ)}} ×ˢ
      ({x : Fin U × Fin K → unitInterval | x (u, I.kstar u) ∈
        {y : unitInterval | (y : ℝ) ≤ I.muStar u}} ×ˢ Set.univ) := by
    ext z; simp [cellDown]
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, pi_coord,
    pi_coord, volume_gt _ (I.lam_nonneg u) (I.lam_le_one u),
    volume_le _ (muStar_mem I u).1 (muStar_mem I u).2,
    ← ENNReal.ofReal_mul (by linarith [I.lam_le_one u])]

theorem disj_cells (I : Instance U K) (u : Fin U) : Disjoint (cellUp I u) (cellDown I u) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact absurd h1.1 (not_le.mpr h2.1)

theorem prob_cellStay [NeZero K] (I : Instance U K) (u : Fin U) :
    seedLaw U K (cellUp I u ∪ cellDown I u)ᶜ =
      ENNReal.ofReal (1 - I.lam u * (1 - I.muStar u) - (1 - I.lam u) * I.muStar u) := by
  have h1 := I.lam_nonneg u
  have h2 := I.lam_le_one u
  have h3 := muStar_mem I u
  rw [measure_compl ((meas_cellUp I u).union (meas_cellDown I u)) (measure_ne_top _ _),
    measure_univ, measure_union (disj_cells I u) (meas_cellDown I u), prob_cellUp, prob_cellDown,
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by nlinarith)]
  ring_nf

/-! ### One step of the genie chain, for a fixed initial state -/

/-- The section of a set of sample points at a fixed initial queue vector. -/
theorem section_prob_step [NeZero K] (I : Instance U K) (u : Fin U) (l : ℕ) (x : Fin U → ℕ)
    (S : Set ℕ) (T : Set (Seed U K)) (hT : MeasurableSet T) :
    μs U K {s | I.Qstar u l (x, s) ∈ S ∧ s (l + 1) ∈ T} =
      μs U K {s | I.Qstar u l (x, s) ∈ S} * seedLaw U K T := by
  classical
  have hind : iIndepFun (fun (i : ℕ) (s : ℕ → Seed U K) => s i) (μs U K) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw U K) (X := fun _ => id) (fun _ => measurable_id)
  have hI := hind.indepFun_finset (Finset.range (l + 1)) {l + 1} (by simp)
    (fun i => measurable_pi_apply i)
  let z0 : Seed U K := (fun _ => 0, fun _ => 0, 0, ⟨0, Nat.pos_of_neZero K⟩)
  let ext : (Finset.range (l + 1) → Seed U K) → (ℕ → Seed U K) := fun v i =>
    if h : i ∈ Finset.range (l + 1) then v ⟨i, h⟩ else z0
  have hext : Measurable ext := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i ∈ Finset.range (l + 1)
    · simp only [ext, h, dite_true]; exact measurable_pi_apply _
    · simp only [ext, h, dite_false]; exact measurable_const
  let A : Set (Finset.range (l + 1) → Seed U K) := {v | I.Qstar u l (x, ext v) ∈ S}
  have hA : MeasurableSet A :=
    ((meas_Qstar I u l).comp (measurable_const.prodMk hext)) (Set.to_countable S).measurableSet
  let B : Set (({l + 1} : Finset ℕ) → Seed U K) := {v | v ⟨l + 1, by simp⟩ ∈ T}
  have hB : MeasurableSet B := (measurable_pi_apply _) hT
  have hpre : ∀ s : ℕ → Seed U K, I.Qstar u l (x, ext (fun i => s i)) = I.Qstar u l (x, s) := by
    intro s
    refine Qstar_congr I u l (x, ext (fun i => s i)) (x, s) rfl ?_
    intro i hi
    have : i ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by omega)
    show ext (fun i => s i) i = s i
    simp only [ext, dif_pos this]
  have e1 : (fun s (i : Finset.range (l + 1)) => s (i : ℕ)) ⁻¹' A = {s | I.Qstar u l (x, s) ∈ S} := by
    ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A]; rw [hpre]
  have e2 : (fun (s : ℕ → Seed U K) (i : ({l + 1} : Finset ℕ)) => s (i : ℕ)) ⁻¹' B = {s | s (l + 1) ∈ T} := by
    ext s; simp [B]
  have h := hI.measure_inter_preimage_eq_mul A B hA hB
  rw [e1, e2] at h
  have e3 : (μs U K) {s | s (l + 1) ∈ T} = seedLaw U K T := by
    have := Measure.map_apply (μ := μs U K) (measurable_pi_apply (l + 1)) hT
    rw [Measure.infinitePi_map_eval] at this
    rw [this]; rfl
  rw [← e3, ← h]
  rfl
/-! ### The one-step recursion for a fixed initial state -/

theorem meas_sec (I : Instance U K) (u : Fin U) (l : ℕ) (x : Fin U → ℕ) :
    Measurable fun s : ℕ → Seed U K => I.Qstar u l (x, s) :=
  (meas_Qstar I u l).comp (measurable_const.prodMk measurable_id)

theorem meas_piece (I : Instance U K) (u : Fin U) (l : ℕ) (x : Fin U → ℕ) (S : Set ℕ)
    (T : Set (Seed U K)) (hT : MeasurableSet T) :
    MeasurableSet {s : ℕ → Seed U K | I.Qstar u l (x, s) ∈ S ∧ s (l + 1) ∈ T} :=
  ((meas_sec I u l x) (Set.to_countable S).measurableSet).inter ((measurable_pi_apply (l + 1)) hT)

theorem Qstar_succ_up (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K)
    (h : ω.2 (l + 1) ∈ cellUp I u) : I.Qstar u (l + 1) ω = I.Qstar u l ω + 1 := by
  show I.Qstar u l ω + I.A u (l + 1) ω - I.R u (I.kstar u) (l + 1) ω = _
  have hA : I.A u (l + 1) ω = 1 := by unfold Instance.A; rw [if_pos h.1]
  have hR : I.R u (I.kstar u) (l + 1) ω = 0 := by
    unfold Instance.R; rw [if_neg (show ¬ _ ≤ I.mu u (I.kstar u) from not_le.mpr h.2)]
  rw [hA, hR]; rfl

theorem Qstar_succ_down (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K)
    (h : ω.2 (l + 1) ∈ cellDown I u) : I.Qstar u (l + 1) ω = I.Qstar u l ω - 1 := by
  show I.Qstar u l ω + I.A u (l + 1) ω - I.R u (I.kstar u) (l + 1) ω = _
  have hA : I.A u (l + 1) ω = 0 := by unfold Instance.A; rw [if_neg (not_le.mpr h.1)]
  have hR : I.R u (I.kstar u) (l + 1) ω = 1 := by
    unfold Instance.R; rw [if_pos (show _ ≤ I.mu u (I.kstar u) from h.2)]
  rw [hA, hR]; rfl

theorem Qstar_succ_stay (I : Instance U K) (u : Fin U) (l : ℕ) (ω : Ω U K)
    (h1 : ω.2 (l + 1) ∉ cellUp I u) (h2 : ω.2 (l + 1) ∉ cellDown I u) :
    I.Qstar u (l + 1) ω = I.Qstar u l ω := by
  show I.Qstar u l ω + I.A u (l + 1) ω - I.R u (I.kstar u) (l + 1) ω = _
  simp only [cellUp, cellDown, Set.mem_ofPred_eq, not_and, not_lt, not_le,
    Instance.muStar] at h1 h2
  unfold Instance.A Instance.R
  by_cases ha : (((ω.2 (l + 1)).1 u : unitInterval) : ℝ) ≤ I.lam u
  · have hr := h1 ha
    rw [if_pos ha, if_pos hr]; omega
  · have hr : ¬ (((ω.2 (l + 1)).2.1 (u, I.kstar u) : unitInterval) : ℝ) ≤ I.mu u (I.kstar u) :=
      fun hr => absurd (h2 (not_le.mp ha)) (not_lt.mpr hr)
    rw [if_neg ha, if_neg hr]; omega

theorem step_section [NeZero K] (I : Instance U K) (u : Fin U) (l n : ℕ) (hn : 1 ≤ n)
    (x : Fin U → ℕ) :
    μs U K {s | n ≤ I.Qstar u (l + 1) (x, s)} =
      μs U K {s | n ≤ I.Qstar u l (x, s)} * seedLaw U K (cellUp I u ∪ cellDown I u)ᶜ +
      μs U K {s | n - 1 ≤ I.Qstar u l (x, s)} * seedLaw U K (cellUp I u) +
      μs U K {s | n + 1 ≤ I.Qstar u l (x, s)} * seedLaw U K (cellDown I u) := by
  have hst := ((meas_cellUp I u).union (meas_cellDown I u)).compl
  have hset : {s : ℕ → Seed U K | n ≤ I.Qstar u (l + 1) (x, s)} =
      ({s | I.Qstar u l (x, s) ∈ Set.Ici n ∧ s (l + 1) ∈ (cellUp I u ∪ cellDown I u)ᶜ} ∪
        {s | I.Qstar u l (x, s) ∈ Set.Ici (n - 1) ∧ s (l + 1) ∈ cellUp I u}) ∪
        {s | I.Qstar u l (x, s) ∈ Set.Ici (n + 1) ∧ s (l + 1) ∈ cellDown I u} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_compl_iff]
    by_cases hU : s (l + 1) ∈ cellUp I u
    · have hD : s (l + 1) ∉ cellDown I u := Set.disjoint_left.mp (disj_cells I u) hU
      rw [Qstar_succ_up I u l (x, s) hU]
      constructor
      · intro h; exact Or.inl (Or.inr ⟨by omega, hU⟩)
      · rintro ((⟨_, h'⟩ | ⟨h, _⟩) | ⟨_, h'⟩)
        · exact absurd (Or.inl hU) h'
        · omega
        · exact absurd h' hD
    · by_cases hD : s (l + 1) ∈ cellDown I u
      · rw [Qstar_succ_down I u l (x, s) hD]
        constructor
        · intro h; exact Or.inr ⟨by omega, hD⟩
        · rintro ((⟨_, h'⟩ | ⟨_, h'⟩) | ⟨h, _⟩)
          · exact absurd (Or.inr hD) h'
          · exact absurd h' hU
          · omega
      · rw [Qstar_succ_stay I u l (x, s) hU hD]
        constructor
        · intro h; exact Or.inl (Or.inl ⟨h, fun h' => h'.elim hU hD⟩)
        · rintro ((⟨h, _⟩ | ⟨_, h'⟩) | ⟨_, h'⟩)
          · exact h
          · exact absurd h' hU
          · exact absurd h' hD
  have hd1 : Disjoint {s : ℕ → Seed U K | I.Qstar u l (x, s) ∈ Set.Ici n ∧
      s (l + 1) ∈ (cellUp I u ∪ cellDown I u)ᶜ}
      {s | I.Qstar u l (x, s) ∈ Set.Ici (n - 1) ∧ s (l + 1) ∈ cellUp I u} := by
    rw [Set.disjoint_left]; intro s h1 h2; exact h1.2 (Or.inl h2.2)
  have hd2 : Disjoint ({s : ℕ → Seed U K | I.Qstar u l (x, s) ∈ Set.Ici n ∧
      s (l + 1) ∈ (cellUp I u ∪ cellDown I u)ᶜ} ∪
      {s | I.Qstar u l (x, s) ∈ Set.Ici (n - 1) ∧ s (l + 1) ∈ cellUp I u})
      {s | I.Qstar u l (x, s) ∈ Set.Ici (n + 1) ∧ s (l + 1) ∈ cellDown I u} := by
    rw [Set.disjoint_left]; intro s h1 h2
    rcases h1 with h1 | h1
    · exact h1.2 (Or.inr h2.2)
    · exact Set.disjoint_left.mp (disj_cells I u) h1.2 h2.2
  rw [hset, measure_union hd2 (meas_piece I u l x _ _ (meas_cellDown I u)),
    measure_union hd1 (meas_piece I u l x _ _ (meas_cellUp I u)),
    section_prob_step I u l x _ _ hst, section_prob_step I u l x _ _ (meas_cellUp I u),
    section_prob_step I u l x _ _ (meas_cellDown I u)]
  rfl


/-! ### Integrating over the initial state -/

theorem meas_Qge (I : Instance U K) (u : Fin U) (l n : ℕ) :
    MeasurableSet {ω : Ω U K | n ≤ I.Qstar u l ω} :=
  measurableSet_le measurable_const (meas_Qstar I u l)

theorem P_Qge [NeZero K] (I : Instance U K) (u : Fin U) (l n : ℕ) :
    I.P {ω | n ≤ I.Qstar u l ω} = ∫⁻ x, μs U K {s | n ≤ I.Qstar u l (x, s)} ∂I.initLaw := by
  rw [Instance.P, Measure.prod_apply (meas_Qge I u l n)]
  rfl

theorem meas_kfun [NeZero K] (I : Instance U K) (u : Fin U) (l n : ℕ) :
    Measurable fun x : Fin U → ℕ => μs U K {s | n ≤ I.Qstar u l (x, s)} :=
  measurable_measure_prodMk_left (ν := μs U K) (meas_Qge I u l n)

theorem initLaw_ge (I : Instance U K) (u : Fin U) (n : ℕ) :
    I.initLaw {q | n ≤ q u} ≤ ENNReal.ofReal (I.rho u ^ n) := by
  classical
  rw [Instance.initLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let N : ℕ := F.sup (fun q => Finset.univ.sup q) + n + 1
  let Sv : Fin U → Finset ℕ := fun v => if v = u then Finset.Ico n N else Finset.range N
  have hnn : ∀ q : Fin U → ℕ, 0 ≤ ∏ v, (1 - I.rho v) * I.rho v ^ q v := by
    intro q
    exact Finset.prod_nonneg fun v _ =>
      mul_nonneg (by linarith [rho_le_one I v]) (pow_nonneg (rho_nonneg I v) _)
  have h1 : ∑ q ∈ F, ENNReal.ofReal (∏ v, (1 - I.rho v) * I.rho v ^ q v) *
      Measure.dirac q {q | n ≤ q u} ≤
      ∑ q ∈ Fintype.piFinset Sv, ENNReal.ofReal (∏ v, (1 - I.rho v) * I.rho v ^ q v) := by
    calc ∑ q ∈ F, ENNReal.ofReal (∏ v, (1 - I.rho v) * I.rho v ^ q v) *
          Measure.dirac q {q | n ≤ q u}
        = ∑ q ∈ F.filter (fun q => n ≤ q u),
            ENNReal.ofReal (∏ v, (1 - I.rho v) * I.rho v ^ q v) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Measure.dirac_apply]
          by_cases h : n ≤ q u
          · rw [Set.indicator_of_mem (show q ∈ {q : Fin U → ℕ | n ≤ q u} from h), if_pos h]
            simp
          · rw [Set.indicator_of_notMem (show q ∉ {q : Fin U → ℕ | n ≤ q u} from h), if_neg h]
            simp
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset
          intro q hq
          simp only [Finset.mem_filter] at hq
          rw [Fintype.mem_piFinset]
          intro v
          have h1 : q v ≤ Finset.univ.sup q := Finset.le_sup (f := q) (Finset.mem_univ v)
          have h2 : Finset.univ.sup q ≤ F.sup (fun q => Finset.univ.sup q) :=
            Finset.le_sup (f := fun q => Finset.univ.sup q) hq.1
          by_cases hv : v = u
          · subst hv
            simp only [Sv, if_true, Finset.mem_Ico]
            exact ⟨hq.2, by omega⟩
          · simp only [Sv, hv, if_false, Finset.mem_range]
            omega
  refine h1.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => hnn q),
    ← Finset.prod_univ_sum (t := Sv) (f := fun v m => (1 - I.rho v) * I.rho v ^ m)]
  apply ENNReal.ofReal_le_ofReal
  have hb : ∀ v, ∑ m ∈ Sv v, (1 - I.rho v) * I.rho v ^ m ≤ if v = u then I.rho u ^ n else 1 := by
    intro v
    by_cases hv : v = u
    · subst hv
      simp only [Sv, if_true]
      rw [Finset.sum_Ico_eq_sub _ (by omega), geom_partial, geom_partial]
      linarith [pow_nonneg (rho_nonneg I v) N]
    · simp only [Sv, hv, if_false]
      rw [geom_partial]
      linarith [pow_nonneg (rho_nonneg I v) N]
  calc ∏ v, ∑ m ∈ Sv v, (1 - I.rho v) * I.rho v ^ m
      ≤ ∏ v, (if v = u then I.rho u ^ n else 1) := by
        apply Finset.prod_le_prod
        · intro v _
          exact Finset.sum_nonneg fun m _ =>
            mul_nonneg (by linarith [rho_le_one I v]) (pow_nonneg (rho_nonneg I v) _)
        · intro v _; exact hb v
    _ = I.rho u ^ n := by simp

theorem P_univ_le [NeZero K] (I : Instance U K) : I.P Set.univ ≤ 1 := by
  rw [Instance.P, ← Set.univ_prod_univ, Measure.prod_prod]
  calc I.initLaw Set.univ * μs U K Set.univ ≤ 1 * 1 := by
        gcongr
        · exact initLaw_univ_le I
        · exact prob_le_one
    _ = 1 := one_mul 1

/-- The genie queue keeps the geometric tail of its stationary law:
`P(Q*_u(l) ≥ n) ≤ ρ_u ^ n` for all `l`. -/
theorem Qstar_tail [NeZero K] (I : Instance U K) (u : Fin U) :
    ∀ l n : ℕ, I.P {ω | n ≤ I.Qstar u l ω} ≤ ENNReal.ofReal (I.rho u ^ n) := by
  have hl0 := I.lam_nonneg u
  have hl1 := I.lam_le_one u
  have hm := muStar_mem I u
  have hst : I.lam u < I.muStar u := I.stable u
  have hq : 0 < (1 - I.lam u) * I.muStar u := mul_pos (by linarith) (by linarith)
  have hρ0 := rho_nonneg I u
  have hrho : I.rho u * ((1 - I.lam u) * I.muStar u) = I.lam u * (1 - I.muStar u) := by
    unfold Instance.rho Instance.muStar at *; rw [div_mul_cancel₀ _ hq.ne']
  intro l
  induction l with
  | zero =>
    intro n
    have : {ω : Ω U K | n ≤ I.Qstar u 0 ω} = {q : Fin U → ℕ | n ≤ q u} ×ˢ Set.univ := by
      ext ω; simp [Instance.Qstar]
    rw [this, Instance.P, Measure.prod_prod, measure_univ, mul_one]
    exact initLaw_ge I u n
  | succ l ih =>
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      calc I.P _ ≤ I.P Set.univ := measure_mono (Set.subset_univ _)
        _ ≤ 1 := P_univ_le I
        _ = ENNReal.ofReal (I.rho u ^ 0) := by simp
    · rw [P_Qge]
      simp_rw [step_section I u l n hn]
      have hm1 : Measurable fun x : Fin U → ℕ =>
          μs U K {s | n ≤ I.Qstar u l (x, s)} * seedLaw U K (cellUp I u ∪ cellDown I u)ᶜ +
          μs U K {s | n - 1 ≤ I.Qstar u l (x, s)} * seedLaw U K (cellUp I u) :=
        ((meas_kfun I u l n).mul_const _).add ((meas_kfun I u l (n - 1)).mul_const _)
      have hm2 : Measurable fun x : Fin U → ℕ =>
          μs U K {s | n ≤ I.Qstar u l (x, s)} * seedLaw U K (cellUp I u ∪ cellDown I u)ᶜ :=
        (meas_kfun I u l n).mul_const _
      rw [lintegral_add_left hm1, lintegral_add_left hm2,
        lintegral_mul_const _ (meas_kfun I u l n), lintegral_mul_const _ (meas_kfun I u l (n - 1)),
        lintegral_mul_const _ (meas_kfun I u l (n + 1)), ← P_Qge, ← P_Qge, ← P_Qge,
        prob_cellStay, prob_cellUp, prob_cellDown]
      have e0 := ih n
      have e1 := ih (n - 1)
      have e2 := ih (n + 1)
      have hsP : 0 ≤ 1 - I.lam u * (1 - I.muStar u) - (1 - I.lam u) * I.muStar u := by nlinarith
      calc _ ≤ ENNReal.ofReal (I.rho u ^ n) *
              ENNReal.ofReal (1 - I.lam u * (1 - I.muStar u) - (1 - I.lam u) * I.muStar u) +
            ENNReal.ofReal (I.rho u ^ (n - 1)) * ENNReal.ofReal (I.lam u * (1 - I.muStar u)) +
            ENNReal.ofReal (I.rho u ^ (n + 1)) * ENNReal.ofReal ((1 - I.lam u) * I.muStar u) := by
            gcongr
        _ = ENNReal.ofReal (I.rho u ^ n *
              (1 - I.lam u * (1 - I.muStar u) - (1 - I.lam u) * I.muStar u) +
            I.rho u ^ (n - 1) * (I.lam u * (1 - I.muStar u)) +
            I.rho u ^ (n + 1) * ((1 - I.lam u) * I.muStar u)) := by
            have hup : 0 ≤ I.lam u * (1 - I.muStar u) := mul_nonneg hl0 (by linarith)
            have hdn : 0 ≤ (1 - I.lam u) * I.muStar u := hq.le
            rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (pow_nonneg hρ0 _) hsP)
                (mul_nonneg (pow_nonneg hρ0 _) hup)) (mul_nonneg (pow_nonneg hρ0 _) hdn),
              ENNReal.ofReal_add (mul_nonneg (pow_nonneg hρ0 _) hsP)
                (mul_nonneg (pow_nonneg hρ0 _) hup),
              ENNReal.ofReal_mul (pow_nonneg hρ0 _), ENNReal.ofReal_mul (pow_nonneg hρ0 _),
              ENNReal.ofReal_mul (pow_nonneg hρ0 _)]
        _ = ENNReal.ofReal (I.rho u ^ n) := by
            congr 1
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            rw [← hrho]
            ring

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

theorem meas_dep {α β : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] {g : Ω U K → α} (hg : Measurable g) {F : α → Ω U K → β}
    (hF : ∀ a, Measurable (F a)) : Measurable fun ω => F (g ω) ω := by
  have h : Measurable fun p : Ω U K × α => F p.2 p.1 :=
    measurable_from_prod_countable_left (fun a => hF a)
  exact h.comp (measurable_id.prodMk hg)

theorem meas_explore (t : ℕ) : Measurable (explore (U := U) (K := K) t) := by
  unfold explore
  refine Measurable.ite ?_ measurable_const measurable_const
  have : Measurable fun ω : Ω U K => (((ω.2 t).2.2.1 : unitInterval) : ℝ) :=
    measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (meas_seed t))))
  exact measurableSet_lt this measurable_const


theorem meas_step (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (h : Hist U K n) :
    Measurable fun ω => A.step I n h ω := by
  have hκ : Measurable fun ω : Ω U K =>
      (if explore (n + 1) ω = 1 then A.X (ω.2 (n + 1)).2.2.2 else A.proj n h (A.sel n h)) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (meas_explore (n + 1)) (measurableSet_singleton 1)
    · exact (measurable_of_countable A.X).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (meas_seed (n + 1)))))
  unfold QUCBRule.step
  refine hκ.prodMk ?_
  refine measurable_pi_lambda _ fun u => ?_
  exact meas_dep (F := fun (κ : Matching U K) ω => I.R u (κ.1 u) (n + 1) ω) hκ
    (fun κ => meas_R I u _ _)

theorem meas_hist (A : QUCBRule U K) (I : Instance U K) (n : ℕ) :
    Measurable (A.hist I n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    show Measurable fun ω => Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) (A.hist I n ω)
      (A.step I n (A.hist I n ω) ω)
    refine meas_dep (F := fun h ω => Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) h
      (A.step I n h ω)) ih (fun h => ?_)
    refine measurable_pi_lambda _ fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using meas_step A I n h
    · simpa using measurable_const


/-- Slot `n + 1` of Q-UCB only reads the seed of slot `n + 1`. -/
theorem step_congr (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (h : Hist U K n) (ω ω' : Ω U K)
    (he : ω.2 (n + 1) = ω'.2 (n + 1)) : A.step I n h ω = A.step I n h ω' := by
  unfold QUCBRule.step explore Instance.R
  rw [he]

/-- The history of the first `n` slots only reads the seeds of slots `1, …, n`. -/
theorem hist_congr (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (ω ω' : Ω U K)
    (he : ∀ i, 1 ≤ i → i ≤ n → ω.2 i = ω'.2 i) : A.hist I n ω = A.hist I n ω' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (fun i hi1 hi2 => he i hi1 (by omega))
    show Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) (A.hist I n ω)
        (A.step I n (A.hist I n ω) ω) =
      Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) (A.hist I n ω')
        (A.step I n (A.hist I n ω') ω')
    rw [h1, step_congr A I n _ ω ω' (he (n + 1) (by omega) le_rfl)]

theorem hist_succ (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (ω : Ω U K) :
    A.hist I (n + 1) ω = Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) (A.hist I n ω)
      (A.step I n (A.hist I n ω) ω) := rfl

theorem count_snoc {n : ℕ} (h : Hist U K n) (e : Matching U K × (Fin U → ℕ)) (u : Fin U)
    (k : Fin K) :
    Hist.count (n := n + 1) (Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) h e) u k =
      h.count u k + (if e.1.1 u = k then 1 else 0) := by
  classical
  unfold Hist.count
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem served_snoc {n : ℕ} (h : Hist U K n) (e : Matching U K × (Fin U → ℕ)) (u : Fin U)
    (k : Fin K) :
    Hist.served (n := n + 1) (Fin.snoc (α := fun _ => Matching U K × (Fin U → ℕ)) h e) u k =
      h.served u k + (if e.1.1 u = k then e.2 u else 0) := by
  classical
  unfold Hist.served
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

theorem count_le_n {n : ℕ} (h : Hist U K n) (u : Fin U) (k : Fin K) : h.count u k ≤ n := by
  unfold Hist.count
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem count_mono (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (k : Fin K) (ω : Ω U K)
    {n n' : ℕ} (hnn : n ≤ n') : (A.hist I n ω).count u k ≤ (A.hist I n' ω).count u k := by
  induction n', hnn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => rw [hist_succ, count_snoc]; omega

theorem gap_le (I : Instance U K) (u : Fin U) (k : Fin K) (hk : k ≠ I.kstar u) :
    I.gap ≤ I.muStar u - I.mu u k := by
  classical
  unfold Instance.gap
  have hmem : (u, k) ∈ I.subPairs := by simp [Instance.subPairs, hk]
  rw [dif_pos ⟨_, hmem⟩]
  exact Finset.inf'_le (fun p : Fin U × Fin K => I.muStar p.1 - I.mu p.1 p.2) hmem

theorem gap_pos (I : Instance U K) (u : Fin U) (hK : 2 ≤ K) : 0 < I.gap := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : Fin K, k ≠ I.kstar u := by
    by_cases h : (I.kstar u).val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
  have hmem : (u, k) ∈ I.subPairs := by simp [Instance.subPairs, hk]
  unfold Instance.gap
  rw [dif_pos ⟨_, hmem⟩]
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' ⟨_, hmem⟩
    (fun p : Fin U × Fin K => I.muStar p.1 - I.mu p.1 p.2)
  rw [hpe]
  simp only [Instance.subPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have := I.kstar_unique p.1 p.2 hp
  unfold Instance.muStar; linarith

theorem gap_le_one (I : Instance U K) (u : Fin U) (hK : 2 ≤ K) : I.gap ≤ 1 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin K, k ≠ I.kstar u := by
    by_cases h : (I.kstar u).val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
  have := gap_le I u k hk
  unfold Instance.muStar at this
  linarith [I.mu_le_one u (I.kstar u), I.mu_nonneg u k]

theorem sel_eq_kstar (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (h : Hist U K n)
    (hc : ∀ u k, h.count u k ≠ 0)
    (hopt : ∀ u, I.muStar u < h.ucbIndex (n + 1) u (I.kstar u))
    (hbad : ∀ u k, k ≠ I.kstar u → h.ucbIndex (n + 1) u k < I.muStar u) (u : Fin U) :
    A.sel n h u = I.kstar u := by
  by_contra hne
  have := (A.sel_spec n h u).2 (fun k => hc u k) (I.kstar u)
  linarith [hbad u _ hne, hopt u]

theorem proj_eq_kstar (A : QUCBRule U K) (I : Instance U K) (n : ℕ) (h : Hist U K n)
    (hsel : ∀ u, A.sel n h u = I.kstar u) (u : Fin U) :
    (A.proj n h (A.sel n h)).1 u = I.kstar u := by
  classical
  have hp := A.proj_spec n h (A.sel n h) ⟨I.kstar, I.kstar_injective⟩
  have h0 : hamming ⟨I.kstar, I.kstar_injective⟩ (A.sel n h) = 0 := by
    unfold hamming
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; simp [hsel]
  rw [h0] at hp
  unfold hamming at hp
  have h1 := Nat.le_zero.mp hp
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
  have h2 := h1 (Finset.mem_univ u)
  push Not at h2
  rw [h2, hsel]

/-- The UCB index of a link exceeds `μ₀` if its centred service sum is not too low. -/
theorem ucb_gt_of (n : ℕ) (h : Hist U K n) (u : Fin U) (k : Fin K) (μ0 : ℝ)
    (hs : 0 < h.count u k)
    (hdev : -((h.count u k : ℝ) * √(Real.log ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * h.count u k))) <
      (h.served u k : ℝ) - μ0 * h.count u k) :
    μ0 < h.ucbIndex (n + 1) u k := by
  unfold Hist.ucbIndex Hist.muHat
  have hs' : (0 : ℝ) < h.count u k := by exact_mod_cast hs
  set b := √(Real.log ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * h.count u k))
  have : μ0 - b < (h.served u k : ℝ) / h.count u k := by
    rw [lt_div_iff₀ hs']; nlinarith
  linarith

/-- The UCB index of a sub-optimal link is below `μ*` if its centred service sum is not too
high and its exploration bonus is small. -/
theorem ucb_lt_of (n : ℕ) (h : Hist U K n) (u : Fin U) (k : Fin K) (μk μ1 Δ : ℝ)
    (hs : 0 < h.count u k)
    (hdev : (h.served u k : ℝ) - μk * h.count u k < 0.42 * h.count u k * Δ)
    (hb : √(Real.log ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * h.count u k)) ≤ 0.58 * Δ)
    (hgap : μk + Δ ≤ μ1) :
    h.ucbIndex (n + 1) u k < μ1 := by
  unfold Hist.ucbIndex Hist.muHat
  have hs' : (0 : ℝ) < h.count u k := by exact_mod_cast hs
  have : (h.served u k : ℝ) / h.count u k < μk + 0.42 * Δ := by
    rw [div_lt_iff₀ hs']; nlinarith
  linarith

/-- Too few samples of some link at the start of the late window. -/
def badCount (A : QUCBRule U K) (I : Instance U K) (n0 : ℕ) (s0 : ℝ) : Set (Ω U K) :=
  {ω | ∃ u k, ((A.hist I n0 ω).count u k : ℝ) ≤ s0}

/-- A sub-optimal link with many samples has a high empirical mean (event (8) fails). -/
def badSub (A : QUCBRule U K) (I : Instance U K) (n0 t : ℕ) (s0 Δ : ℝ) : Set (Ω U K) :=
  {ω | ∃ u k, k ≠ I.kstar u ∧ ∃ n, n0 ≤ n ∧ n < t ∧
    s0 < ((A.hist I n ω).count u k : ℝ) ∧
    0.42 * ((A.hist I n ω).count u k : ℝ) * Δ ≤
      ((A.hist I n ω).served u k : ℝ) - I.mu u k * (A.hist I n ω).count u k}

/-- The optimal link has a low UCB index (event (7) fails). -/
def badOpt (A : QUCBRule U K) (I : Instance U K) (n0 t : ℕ) : Set (Ω U K) :=
  {ω | ∃ u n, n0 ≤ n ∧ n < t ∧ 0 < (A.hist I n ω).count u (I.kstar u) ∧
    ((A.hist I n ω).served u (I.kstar u) : ℝ) -
        I.mu u (I.kstar u) * (A.hist I n ω).count u (I.kstar u) ≤
      -(((A.hist I n ω).count u (I.kstar u) : ℝ) *
        √(Real.log ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (A.hist I n ω).count u (I.kstar u))))}

/-- Outside the three bad events, Q-UCB never exploits a sub-optimal link in the late window. -/
theorem E1late_compl_sub (A : QUCBRule U K) (I : Instance U K) (β : ℝ) (t : ℕ) (s0 Δ : ℝ)
    (hs0 : 0 ≤ s0) (hgap : ∀ u k, k ≠ I.kstar u → I.mu u k + Δ ≤ I.muStar u)
    (hb : ∀ n (s : ℕ), n < t → s0 < s →
      √(Real.log ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (s : ℝ))) ≤ 0.58 * Δ) :
    (A.E1late I β t)ᶜ ⊆ badCount A I (lateStart K β t) s0 ∪
      badSub A I (lateStart K β t) t s0 Δ ∪ badOpt A I (lateStart K β t) t := by
  classical
  intro ω hω
  by_contra hc
  apply hω
  simp only [Set.mem_union, not_or] at hc
  obtain ⟨⟨h6, h8⟩, h7⟩ := hc
  simp only [badCount, badSub, badOpt, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h6 h8 h7
  simp only [QUCBRule.E1late, Set.mem_ofPred_eq]
  refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun u _ =>
    Finset.sum_eq_zero fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  simp only [Finset.mem_Ioc] at hl
  set n := l - 1 with hn
  have hln : l = n + 1 := by omega
  have hn0 : lateStart K β t ≤ n := by omega
  have hnt : n < t := by omega
  set h := A.hist I n ω with hh
  have hcnt : ∀ u k, s0 < (h.count u k : ℝ) := fun u k =>
    lt_of_lt_of_le (h6 u k) (by exact_mod_cast count_mono A I u k ω hn0)
  have hc0 : ∀ u k, 0 < h.count u k := fun u k => by
    have := hs0.trans_lt (hcnt u k); exact_mod_cast this
  have hsel : ∀ u, A.sel n h u = I.kstar u := by
    refine sel_eq_kstar A I n h (fun u k => (hc0 u k).ne') (fun u => ?_) (fun u k hk => ?_)
    · refine ucb_gt_of n h u (I.kstar u) (I.muStar u) (hc0 u _) ?_
      exact h7 u n hn0 hnt (hc0 u _)
    · exact ucb_lt_of n h u k (I.mu u k) (I.muStar u) Δ (hc0 u k)
        (h8 u k hk n hn0 hnt (hcnt u k)) (hb n _ hnt (hcnt u k)) (hgap u k hk)
  unfold QUCBRule.exploit
  rw [if_neg]
  rintro ⟨hex, hκ⟩
  have hκ' : (A.kappa I l ω).1 u = I.kstar u := by
    unfold QUCBRule.kappa QUCBRule.step
    rw [← hn, ← hh]
    simp only
    rw [show n + 1 = l by omega, hex, if_neg (by norm_num)]
    exact proj_eq_kstar A I n h hsel u
  exact hk (hκ.symm.trans hκ')

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

theorem ub_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (S : Finset ι)
    (f : ι → Set α) (c : ℝ) (h : ∀ i ∈ S, μ.real (f i) ≤ c) :
    μ.real (⋃ i ∈ S, f i) ≤ S.card * c := by
  refine (measureReal_biUnion_finset_le S f).trans ?_
  have := Finset.sum_le_card_nsmul S (fun i => μ.real (f i)) c h
  simpa [nsmul_eq_mul] using this

theorem ub_finset_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (S : Finset ι)
    (f : ι → Set α) (c : ℝ) (N : ℕ) (hc : 0 ≤ c) (hN : S.card ≤ N)
    (h : ∀ i ∈ S, μ.real (f i) ≤ c) :
    μ.real (⋃ i ∈ S, f i) ≤ N * c := by
  refine (ub_finset μ S f c h).trans ?_
  have : (S.card : ℝ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_right this hc

theorem P_badCount [NeZero K] (A : QUCBRule U K) (I : Instance U K) (n0 : ℕ) (s0 : ℝ) :
    I.P.real (badCount A I n0 s0) ≤ U * (K * Real.exp (1 * s0 - (1 - Real.exp (-1)) *
      ∑ j ∈ Finset.Icc 1 n0, exploreProb K j / K)) := by
  have hset : badCount A I n0 s0 = ⋃ u ∈ (Finset.univ : Finset (Fin U)),
      ⋃ k ∈ (Finset.univ : Finset (Fin K)), {ω | ((A.hist I n0 ω).count u k : ℝ) ≤ s0} := by
    ext ω; simp [badCount]
  rw [hset]
  refine ub_finset_le _ _ _ _ U (by positivity) (by simp) fun u _ => ?_
  refine ub_finset_le _ _ _ _ K (by positivity) (by simp) fun k _ => ?_
  exact QueueBandit.QUCB.lemma_11L_counts I A u k n0 s0 1 zero_le_one

theorem P_badSub [NeZero K] (A : QUCBRule U K) (I : Instance U K) (n0 t : ℕ) (s0 Δ : ℝ) (hs0 : 0 ≤ s0) (hΔ : 0 ≤ Δ) :
    I.P.real (badSub A I n0 t s0 Δ) ≤
      U * (K * (t * (t * Real.exp (-(0.3528 * s0 * Δ ^ 2))))) := by
  classical
  have hsub : badSub A I n0 t s0 Δ ⊆ ⋃ u ∈ (Finset.univ : Finset (Fin U)),
      ⋃ k ∈ (Finset.univ : Finset (Fin K)), ⋃ n ∈ Finset.Ico n0 t,
        ⋃ s ∈ (Finset.Icc 1 t).filter (fun s : ℕ => s0 < s),
          {ω | (A.hist I n ω).count u k = s ∧
            0.42 * (s : ℝ) * Δ ≤ ((A.hist I n ω).served u k : ℝ) - I.mu u k * s} := by
    rintro ω ⟨u, k, _, n, hn0, hnt, hs, hdev⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, Finset.mem_Ico, Finset.mem_filter,
      Finset.mem_Icc, Set.mem_ofPred_eq, exists_true_left]
    have h1 : 1 ≤ (A.hist I n ω).count u k := by
      have : (0 : ℝ) < (A.hist I n ω).count u k := hs0.trans_lt hs
      exact_mod_cast this
    have h2 := count_le_n (A.hist I n ω) u k
    exact ⟨u, k, n, ⟨hn0, hnt⟩, _, ⟨⟨h1, by omega⟩, hs⟩, rfl, hdev⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  have he : 0 ≤ Real.exp (-(0.3528 * s0 * Δ ^ 2)) := (Real.exp_pos _).le
  refine ub_finset_le _ _ _ _ U (by positivity) (by simp) fun u _ => ?_
  refine ub_finset_le _ _ _ _ K (by positivity) (by simp) fun k _ => ?_
  refine ub_finset_le _ _ _ _ t (by positivity) (by simp) fun n _ => ?_
  refine ub_finset_le _ _ _ _ t he ((Finset.card_filter_le _ _).trans (by simp)) fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hs
  have hs1 : 0 < s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  refine ((QueueBandit.QUCB.lemma_11L_hoeffding I A u k n s hs1 (0.42 * s * Δ)
    (by positivity)).1).trans ?_
  apply Real.exp_le_exp.mpr
  have e : 2 * (0.42 * (s : ℝ) * Δ) ^ 2 / s = 0.3528 * s * Δ ^ 2 := by field_simp; ring
  rw [e]
  have : 0.3528 * s0 * Δ ^ 2 ≤ 0.3528 * s * Δ ^ 2 := by
    have := hs.2.le; have : 0 ≤ Δ ^ 2 := sq_nonneg Δ; nlinarith
  linarith

theorem P_badOpt [NeZero K] (A : QUCBRule U K) (I : Instance U K) (n0 t : ℕ) (g : ℝ) (hg : 0 ≤ g)
    (hlog : ∀ n : ℕ, n0 ≤ n → g ≤ Real.log ((n + 1 : ℕ) : ℝ)) :
    I.P.real (badOpt A I n0 t) ≤ U * (t * (t * Real.exp (-g ^ 2))) := by
  classical
  have hsub : badOpt A I n0 t ⊆ ⋃ u ∈ (Finset.univ : Finset (Fin U)),
      ⋃ n ∈ Finset.Ico n0 t, ⋃ s ∈ Finset.Icc 1 t,
          {ω | (A.hist I n ω).count u (I.kstar u) = s ∧
            ((A.hist I n ω).served u (I.kstar u) : ℝ) - I.mu u (I.kstar u) * s ≤
              -((s : ℝ) * √(Real.log ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (s : ℝ))))} := by
    rintro ω ⟨u, n, hn0, hnt, hs, hdev⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, Finset.mem_Ico, Finset.mem_Icc, Set.mem_ofPred_eq,
      exists_true_left]
    have h2 := count_le_n (A.hist I n ω) u (I.kstar u)
    exact ⟨u, n, ⟨hn0, hnt⟩, _, ⟨hs, by omega⟩, rfl, hdev⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  have he : 0 ≤ Real.exp (-g ^ 2) := (Real.exp_pos _).le
  refine ub_finset_le _ _ _ _ U (by positivity) (by simp) fun u _ => ?_
  refine ub_finset_le _ _ _ _ t (by positivity) (by simp) fun n hn => ?_
  refine ub_finset_le _ _ _ _ t he (by simp) fun s hs => ?_
  simp only [Finset.mem_Icc, Finset.mem_Ico] at hs hn
  have hs1 : 0 < s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  set ℓ := Real.log ((n + 1 : ℕ) : ℝ) with hℓ
  have hℓg : g ≤ ℓ := hlog n hn.1
  refine ((QueueBandit.QUCB.lemma_11L_hoeffding I A u (I.kstar u) n s hs1
    ((s : ℝ) * √(ℓ ^ 2 / (2 * (s : ℝ)))) (by positivity)).2).trans ?_
  apply Real.exp_le_exp.mpr
  have hsq : √(ℓ ^ 2 / (2 * (s : ℝ))) ^ 2 = ℓ ^ 2 / (2 * s) := Real.sq_sqrt (by positivity)
  have e : 2 * ((s : ℝ) * √(ℓ ^ 2 / (2 * (s : ℝ)))) ^ 2 / s = ℓ ^ 2 := by
    rw [mul_pow, hsq]; field_simp
  rw [e]
  have : g ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hg hℓg 2
  linarith

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

theorem exploreProb_nonneg (K l : ℕ) : 0 ≤ exploreProb K l :=
  le_min zero_le_one (by positivity)

theorem exploreProb_le_one (K l : ℕ) : exploreProb K l ≤ 1 := min_le_left _ _

/-- The explore indicator of slot `l` read from one seed. -/
noncomputable def eS (U K : ℕ) (l : ℕ) (z : Seed U K) : ℝ :=
  if ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l then 1 else 0

theorem explore_eq (l : ℕ) (ω : Ω U K) : (explore l ω : ℝ) = eS U K l (ω.2 l) := by
  unfold explore eS; split_ifs <;> simp

theorem meas_eS (l : ℕ) : Measurable (eS U K l) := by
  unfold eS
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (measurable_subtype_coe.comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const

theorem eS_mem (l : ℕ) (z : Seed U K) : eS U K l z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold eS; split_ifs <;> simp

theorem volume_lt (p : ℝ) (_h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (volume : Measure unitInterval) {y | (y : ℝ) < p} = ENNReal.ofReal p := by
  rw [unitInterval.volume_apply]
  have : Subtype.val '' {y : unitInterval | (y : ℝ) < p} = Set.Ico 0 p := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩
    · rintro ⟨hx0, hxp⟩; exact ⟨⟨x, hx0, hxp.le.trans h1⟩, hxp, rfl⟩
  rw [this, Real.volume_Ico, sub_zero]

theorem seed_explore_prob [NeZero K] (l : ℕ) :
    seedLaw U K {z | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l} =
      ENNReal.ofReal (exploreProb K l) := by
  have : {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l} =
      Set.univ ×ˢ (Set.univ ×ˢ ({y : unitInterval | (y : ℝ) < exploreProb K l} ×ˢ Set.univ)) := by
    ext z; simp
  rw [this, seedLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, measure_univ, one_mul, one_mul, mul_one,
    volume_lt _ (exploreProb_nonneg K l) (exploreProb_le_one K l)]

theorem integral_eS [NeZero K] (l : ℕ) :
    ∫ z, eS U K l z ∂(seedLaw U K) = exploreProb K l := by
  have hm : MeasurableSet {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l} :=
    measurableSet_lt (measurable_subtype_coe.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const
  have : eS U K l = {z : Seed U K | ((z.2.2.1 : unitInterval) : ℝ) < exploreProb K l}.indicator 1 := by
    funext z; unfold eS; split_ifs with h
    · rw [Set.indicator_of_mem (show z ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem (show z ∉ _ from h)]
  rw [this, integral_indicator_one hm, measureReal_def, seed_explore_prob,
    ENNReal.toReal_ofReal (exploreProb_nonneg K l)]

theorem mgf_eS [NeZero K] (l : ℕ) (θ : ℝ) :
    mgf (fun y : ℕ → Seed U K => eS U K l (y l)) (μs U K) θ ≤
      Real.exp ((Real.exp θ - 1) * exploreProb K l) := by
  have hpt : ∀ z : Seed U K, Real.exp (θ * eS U K l z) = 1 + (Real.exp θ - 1) * eS U K l z := by
    intro z; unfold eS; split_ifs <;> simp
  have hint : Integrable (eS U K l) (seedLaw U K) :=
    Integrable.of_mem_Icc 0 1 (meas_eS l).aemeasurable (Filter.Eventually.of_forall (eS_mem l))
  have h1 : mgf (fun y : ℕ → Seed U K => eS U K l (y l)) (μs U K) θ =
      1 + (Real.exp θ - 1) * exploreProb K l := by
    unfold mgf
    rw [integral_coord (fun z => Real.exp (θ * eS U K l z))
      (Real.measurable_exp.comp ((meas_eS l).const_mul θ)) l]
    simp_rw [hpt]
    rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, integral_eS]
    simp
  rw [h1]
  linarith [Real.add_one_le_exp ((Real.exp θ - 1) * exploreProb K l)]

/-- Chernoff bound for the number of explore slots in a finite set of slots, under the seed law. -/
theorem chernoff_explore_seed [NeZero K] (S : Finset ℕ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    (μs U K).real {y | a ≤ ∑ l ∈ S, eS U K l (y l)} ≤
      Real.exp (-θ * a + (Real.exp θ - 1) * ∑ l ∈ S, exploreProb K l) := by
  set X : ℕ → (ℕ → Seed U K) → ℝ := fun l y => eS U K l (y l) with hX
  have hind : iIndepFun X (μs U K) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw U K) (X := fun l => eS U K l)
      (fun l => meas_eS l)
  have hmeas : ∀ l, Measurable (X l) := fun l => (meas_eS l).comp (measurable_pi_apply l)
  have hsum : {y | a ≤ ∑ l ∈ S, eS U K l (y l)} = {y | a ≤ (∑ l ∈ S, X l) y} := by
    ext y; simp [hX, Finset.sum_apply]
  have hbdd : ∀ y, (∑ l ∈ S, X l) y ∈ Set.Icc (0 : ℝ) S.card := by
    intro y
    rw [Finset.sum_apply]
    constructor
    · exact Finset.sum_nonneg fun l _ => (eS_mem l (y l)).1
    · calc ∑ l ∈ S, X l y ≤ ∑ _l ∈ S, (1 : ℝ) := Finset.sum_le_sum fun l _ => (eS_mem l (y l)).2
        _ = S.card := by simp
  have hint : Integrable (fun y => Real.exp (θ * (∑ l ∈ S, X l) y)) (μs U K) := by
    refine Integrable.of_mem_Icc 0 (Real.exp (θ * S.card)) ?_ (Filter.Eventually.of_forall ?_)
    · have hm : Measurable (∑ l ∈ S, X l) := by
        rw [show (∑ l ∈ S, X l) = fun y => ∑ l ∈ S, X l y from by
          funext y; simp [Finset.sum_apply]]
        exact Finset.measurable_fun_sum S fun l _ => hmeas l
      exact (Real.measurable_exp.comp (hm.const_mul θ)).aemeasurable
    · intro y
      refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
      exact mul_le_mul_of_nonneg_left (hbdd y).2 hθ
  have hch := measure_ge_le_exp_mul_mgf (μ := μs U K) (X := ∑ l ∈ S, X l) a hθ hint
  rw [hind.mgf_sum hmeas S] at hch
  have hprod : ∏ l ∈ S, mgf (X l) (μs U K) θ ≤
      ∏ l ∈ S, Real.exp ((Real.exp θ - 1) * exploreProb K l) :=
    Finset.prod_le_prod (fun l _ => mgf_nonneg) (fun l _ => mgf_eS l θ)
  rw [← Real.exp_sum] at hprod
  rw [hsum]
  calc (μs U K).real {y | a ≤ (∑ l ∈ S, X l) y}
      ≤ Real.exp (-θ * a) * ∏ l ∈ S, mgf (X l) (μs U K) θ := hch
    _ ≤ Real.exp (-θ * a) * Real.exp (∑ l ∈ S, (Real.exp θ - 1) * exploreProb K l) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-θ * a + (Real.exp θ - 1) * ∑ l ∈ S, exploreProb K l) := by
        rw [← Real.exp_add, Finset.mul_sum]

/-- Chernoff bound for explore counts under `I.P`. -/
theorem chernoff_explore [NeZero K] (I : Instance U K) (S : Finset ℕ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    I.P.real {ω : Ω U K | a ≤ ((∑ l ∈ S, explore l ω : ℕ) : ℝ)} ≤
      Real.exp (-θ * a + (Real.exp θ - 1) * ∑ l ∈ S, exploreProb K l) := by
  have hset : {ω : Ω U K | a ≤ ((∑ l ∈ S, explore l ω : ℕ) : ℝ)} =
      {ω : Ω U K | ω.2 ∈ {y | a ≤ ∑ l ∈ S, eS U K l (y l)}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Nat.cast_sum, explore_eq]
  rw [hset]
  exact (P_real_le_seed I _).trans (chernoff_explore_seed S a θ hθ)

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

theorem log_two_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9

theorem log_two_lt : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)

theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact (Real.exp_one_lt_d9.trans (by norm_num)).le

theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

theorem exp_three_halves_le : Real.exp (3 / 2) ≤ 4.5 := by
  have h : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp 1 ^ 3 < 20.25 := by
    have := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
      _ < 20.25 := by norm_num
  nlinarith [Real.exp_pos (3 / 2)]

/-- `log l − log (l − 1) ≥ 1 / l` for `l ≥ 2`. -/
theorem log_sub_log_pred (l : ℕ) (hl : 2 ≤ l) :
    1 / (l : ℝ) ≤ Real.log l - Real.log ((l - 1 : ℕ) : ℝ) := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hc : (((l - 1 : ℕ)) : ℝ) = l - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hc]
  have h := Real.log_le_sub_one_of_pos (x := ((l : ℝ) - 1) / l) (div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith) (by linarith)] at h
  have : ((l : ℝ) - 1) / l - 1 = -(1 / l) := by field_simp; ring
  linarith

/-- The per-slot bound `min{1, 3K log² l / l} ≤ K (log³ l − log³ (l − 1))` for `l ≥ 3`. -/
theorem exploreProb_le_diff (K : ℕ) (hK : 2 ≤ K) (l : ℕ) (hl : 3 ≤ l) :
    exploreProb K l ≤ K * (Real.log l ^ 3 - Real.log ((l - 1 : ℕ) : ℝ) ^ 3) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have hlpos : (0 : ℝ) < l := by linarith
  set a := Real.log ((l - 1 : ℕ) : ℝ) with ha
  set b := Real.log l with hb
  have hdiff := log_sub_log_pred l (by omega)
  rw [← ha, ← hb] at hdiff
  have ha0 : Real.log 2 ≤ a := by
    rw [ha]; apply Real.log_le_log (by norm_num)
    have : 2 ≤ l - 1 := by omega
    exact_mod_cast this
  have hab : a ≤ b := by
    rw [ha, hb]; apply Real.log_le_log
    · have : 2 ≤ l - 1 := by omega
      have : (2 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    · exact_mod_cast Nat.sub_le l 1
  have hl2 := log_two_gt
  have hcube : b ^ 3 - a ^ 3 = (b - a) * (a ^ 2 + a * b + b ^ 2) := by ring
  by_cases hl8 : l ≤ 8
  · -- small `l`: `exploreProb ≤ 1 ≤ 2 (b³ − a³)`
    have hq : (l : ℝ) / 2 ≤ a ^ 2 + a * b + b ^ 2 := by
      by_cases hl4 : l ≤ 4
      · have hb3 : 1 ≤ b := by
          rw [hb]; refine le_trans one_le_log_three (Real.log_le_log (by norm_num) hl')
        have : (l : ℝ) ≤ 4 := by exact_mod_cast hl4
        nlinarith
      · have ha4 : 2 * Real.log 2 ≤ a := by
          rw [ha, ← Real.log_rpow (by norm_num)]
          apply Real.log_le_log (by norm_num)
          have : 4 ≤ l - 1 := by omega
          have : (4 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast this
          norm_num; linarith
        have : (l : ℝ) ≤ 8 := by exact_mod_cast hl8
        nlinarith
    have hd : (1 : ℝ) / 2 ≤ b ^ 3 - a ^ 3 := by
      rw [hcube]
      have hq0 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith
      calc (1 : ℝ) / 2 = (1 / l) * (l / 2) := by field_simp
        _ ≤ (b - a) * (a ^ 2 + a * b + b ^ 2) := by
          apply mul_le_mul hdiff hq (by positivity) (by linarith [hdiff, div_pos one_pos hlpos])
    calc exploreProb K l ≤ 1 := exploreProb_le_one K l
      _ ≤ 2 * (b ^ 3 - a ^ 3) := by linarith
      _ ≤ K * (b ^ 3 - a ^ 3) := by
          apply mul_le_mul_of_nonneg_right hKr; linarith
  · -- large `l`: mean value theorem and antitonicity of `log x / √x` on `[e², ∞)`
    push Not at hl8
    have hl9 : (9 : ℝ) ≤ l := by exact_mod_cast hl8
    have hc : (((l - 1 : ℕ)) : ℝ) = l - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => Real.log x ^ 3)
      (fun x => 3 * Real.log x ^ 2 * (1 / x)) (show (l : ℝ) - 1 < l by linarith)
      (by
        apply ContinuousOn.pow
        apply Real.continuousOn_log.mono
        intro x hx; simp only [Set.mem_Icc] at hx; simp only [Set.mem_compl_iff,
          Set.mem_singleton_iff]; linarith [hx.1])
      (by
        intro x hx
        simp only [Set.mem_Ioo] at hx
        have hx0 : x ≠ 0 := by linarith
        have h1 := (hasDerivAt_pow 3 (Real.log x)).comp x (Real.hasDerivAt_log hx0)
        have h2 : (3 : ℝ) * Real.log x ^ 2 * (1 / x) =
            ((3 : ℕ) : ℝ) * Real.log x ^ (3 - 1) * x⁻¹ := by norm_num
        rw [h2]; exact h1)
    simp only [Set.mem_Ioo] at hc1
    have hcpos : 0 < c := by linarith
    have hslope : Real.log l ^ 3 - Real.log ((l : ℝ) - 1) ^ 3 = 3 * Real.log c ^ 2 * (1 / c) := by
      rw [hc2]; field_simp; ring
    -- `log c / √c ≥ log l / √l`
    have he : Real.exp 2 ≤ c := by linarith [exp_two_le_eight]
    have hmono := Real.log_div_sqrt_antitoneOn (Set.mem_Ici.mpr he)
      (Set.mem_Ici.mpr (he.trans hc1.2.le)) hc1.2.le
    simp only at hmono
    have hlogc : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
    have hlogl : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
    have hsq : Real.log l ^ 2 / l ≤ Real.log c ^ 2 / c := by
      have h1 : (Real.log l / √(l : ℝ)) ^ 2 ≤ (Real.log c / √c) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hmono
      rwa [div_pow, div_pow, Real.sq_sqrt hcpos.le, Real.sq_sqrt hlpos.le] at h1
    calc exploreProb K l ≤ 3 * K * Real.log l ^ 2 / l := min_le_right _ _
      _ = K * (3 * (Real.log l ^ 2 / l)) := by ring
      _ ≤ K * (3 * (Real.log c ^ 2 / c)) := by gcongr
      _ = K * (b ^ 3 - a ^ 3) := by
          rw [ha, hb, hc, hslope]; ring

/-- Telescoping. -/
theorem sum_Ioc_le_telescope (g G : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ l, a < l → l ≤ b → g l ≤ G l - G (l - 1)) :
    ∑ l ∈ Finset.Ioc a b, g l ≤ G b - G a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have h1 := ih (fun l hl1 hl2 => h l hl1 (by omega))
    have h2 := h (n + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at h2
    linarith

/-- `∑_{l ∈ (t₁, t₂]} min{1, 3K log² l / l} ≤ K (log³ t₂ − log³ t₁)` whenever `t₁ ≥ 2`. -/
theorem sum_exploreProb_le (K : ℕ) (hK : 2 ≤ K) (t₁ t₂ : ℕ) (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    ∑ l ∈ Finset.Ioc t₁ t₂, exploreProb K l ≤
      K * (Real.log t₂ ^ 3 - Real.log t₁ ^ 3) := by
  have := sum_Ioc_le_telescope (fun l => exploreProb K l)
    (fun l => K * Real.log (l : ℝ) ^ 3) t₁ t₂ h₁₂ (fun l hl1 _ => by
      have := exploreProb_le_diff K hK l (by omega)

      linarith)
  beta_reduce at this
  linarith

/-- The same bound for `t₁ = 1 < 3 ≤ t₂`. -/
theorem sum_exploreProb_le_one (K : ℕ) (hK : 2 ≤ K) (t₂ : ℕ) (h₂ : 3 ≤ t₂) :
    ∑ l ∈ Finset.Ioc 1 t₂, exploreProb K l ≤
      K * (Real.log t₂ ^ 3 - Real.log (1 : ℕ) ^ 3) := by
  have hsplit : Finset.Ioc 1 t₂ = insert 2 (insert 3 (Finset.Ioc 3 t₂)) := by
    ext l; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h3 := sum_exploreProb_le K hK 3 t₂ (by norm_num) h₂
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog3 := one_le_log_three
  have : (2 : ℝ) ≤ K * Real.log ((3 : ℕ) : ℝ) ^ 3 := by
    push_cast
    nlinarith [pow_le_pow_left₀ (by norm_num) hlog3 3]
  have e2 := exploreProb_le_one K 2
  have e3 := exploreProb_le_one K 3
  simp only [Nat.cast_one, Real.log_one] at *
  push_cast at *
  nlinarith

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

/-- `exp a ≤ 1 / (32 tᵏ)` from an exponent bound. -/
theorem exp_le_inv32 (t : ℝ) (ht : 0 < t) (k : ℕ) (a : ℝ)
    (h : a ≤ -(k * Real.log t) - 5 * Real.log 2) : Real.exp a ≤ 1 / (32 * t ^ k) := by
  refine (Real.exp_le_exp.mpr h).trans (le_of_eq ?_)
  have e1 : (k : ℝ) * Real.log t = Real.log (t ^ k) := by rw [Real.log_pow]
  have e2 : 5 * Real.log 2 = Real.log 32 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  rw [e1, e2, Real.exp_sub, Real.exp_neg, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
  field_simp

theorem log_two_five : 5 * Real.log 2 ≤ 3.466 := by linarith [log_two_lt]

theorem exp_neg_one_le : Real.exp (-1) ≤ 0.368 := by
  rw [Real.exp_neg]
  have := Real.exp_one_gt_d9
  rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

theorem log_24_ge : 3 ≤ Real.log 24 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr
    _ ≤ 24 := by norm_num

theorem exp_seven_ge : 1000 ≤ Real.exp 7 := by
  have h : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have := Real.exp_one_gt_d9
  calc (1000 : ℝ) ≤ 2.7182818283 ^ 7 := by norm_num
    _ ≤ Real.exp 1 ^ 7 := by gcongr

/-- `L ≥ 10.5` from `g ≤ L − 3` and `4L² ≤ g³`. -/
theorem L_ge (L g : ℝ) (hg0 : 0 ≤ g) (hgL : g ≤ L - 3) (h4 : 4 * L ^ 2 ≤ g ^ 3) : 10.5 ≤ L := by
  by_contra hlt
  push Not at hlt
  set x := L - 3 with hx
  have hx0 : 0 ≤ x := le_trans hg0 hgL
  have hg3 : g ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hg0 hgL 3
  have hx75 : x < 7.5 := by linarith
  have h1 : x ^ 3 ≤ 7.5 * x ^ 2 := by
    have : x ^ 3 = x * x ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hx75.le (sq_nonneg x)
  have hL : L = x + 3 := by linarith
  rw [hL] at h4
  have hq : (3.5 * x + 2.25) * (x - 7.5) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

theorem num_a (g L Δ G m c : ℝ) (hg7 : 7 ≤ g) (hL : 10.5 ≤ L) (hgL : 4 * L ^ 2 ≤ g ^ 3 * Δ ^ 2)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (hG : g - 0.01 ≤ G)
    (hm : 88.56 + (127 / 128) * (G ^ 3 - 170.56) ≤ m) (hc : 0.632 ≤ c) :
    1 * (1.5 * L ^ 2 / Δ ^ 2) - c * m ≤ -(3 * L) - 5 * Real.log 2 := by
  have hl2 := log_two_five
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have hΔ21 : Δ ^ 2 ≤ 1 := by nlinarith
  have hg3 : 0 ≤ g ^ 3 := by positivity
  have hs0 : 1.5 * L ^ 2 / Δ ^ 2 ≤ 0.375 * g ^ 3 := by
    rw [div_le_iff₀ hΔ2]; nlinarith
  have h4 : 4 * L ^ 2 ≤ g ^ 3 := le_trans hgL (by nlinarith)
  have h3L : 3 * L ≤ 0.075 * g ^ 3 := by nlinarith
  have hX : 400 ≤ g ^ 3 := by nlinarith
  have hG0 : 0 ≤ g - 0.01 := by linarith
  have hGc : (g - 0.01) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hG0 hG 3
  have hg2 : 7 * g ^ 2 ≤ g ^ 3 := by
    have : g ^ 3 = g * g ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hg7 (sq_nonneg g)
  have hexp : g ^ 3 - 0.03 * g ^ 2 ≤ (g - 0.01) ^ 3 := by nlinarith
  have hY : 0.9957 * g ^ 3 ≤ G ^ 3 := by nlinarith
  have hm0 : 0 ≤ m := by nlinarith
  have hcm : 0.632 * m ≤ c * m := mul_le_mul_of_nonneg_right hc hm0
  nlinarith

theorem num_b (L : ℝ) (hL : 10.5 ≤ L) : -(0.5292 * L ^ 2) ≤ -(5 * L) - 5 * Real.log 2 := by
  have hl2 := log_two_five
  nlinarith

theorem num_c (g L : ℝ) (hL : 10.5 ≤ L) (hg0 : 0 ≤ g) (h4 : 4 * L ^ 2 ≤ g ^ 3) :
    -(g ^ 2) ≤ -(5 * L) - 5 * Real.log 2 := by
  have hl2 := log_two_five
  have hL0 : 0 ≤ L := by linarith
  have h6 : (5.331 * L) ^ 3 ≤ (g ^ 2) ^ 3 := by
    have e : (g ^ 2) ^ 3 = (g ^ 3) ^ 2 := by ring
    rw [e]
    have : (4 * L ^ 2) ^ 2 ≤ (g ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have h2 : (5.331 * L) ^ 3 ≤ (4 * L ^ 2) ^ 2 := by
      have : (5.331 * L) ^ 3 = 151.50 * L ^ 3 + (5.331 ^ 3 - 151.50) * L ^ 3 := by ring
      have hL3 : 0 ≤ L ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hL hL3]
    linarith
  have h7 : 5.331 * L ≤ g ^ 2 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h6
  linarith

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

theorem eps_pos' (I : Instance U K) (u : Fin U) : 0 < I.eps u := by
  have := I.stable u; unfold Instance.eps Instance.muStar; linarith

theorem eps_le_one' (I : Instance U K) (u : Fin U) : I.eps u ≤ 1 := by
  unfold Instance.eps Instance.muStar; linarith [I.mu_le_one u (I.kstar u), I.lam_nonneg u]

/-- Hoeffding for `∑_{l ∈ S} (A_u(l) − R_{u k*_u}(l))` (mean `−ε_u` per slot). -/
theorem hoeff_AR [NeZero K] (I : Instance U K) (u : Fin U) (S : Finset ℕ) (c : ℝ)
    (hc : 0 ≤ c + I.eps u * S.card) :
    I.P.real {ω : Ω U K | c ≤ ∑ l ∈ S, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ))} ≤
      Real.exp (-(c + I.eps u * S.card) ^ 2 / (2 * S.card)) := by
  set g : Seed U K → ℝ := fun z => aS I u z - rS I u (I.kstar u) z with hg
  have hgm : Measurable g := (meas_aS I u).sub (meas_rS I u _)
  have hgI : ∫ z, g z ∂(seedLaw U K) = -I.eps u := by
    rw [hg, integral_sub, integral_aS, integral_rS]
    · unfold Instance.eps Instance.muStar; ring
    · exact Integrable.of_mem_Icc 0 1 (meas_aS I u).aemeasurable
        (Filter.Eventually.of_forall (aS_mem I u))
    · exact Integrable.of_mem_Icc 0 1 (meas_rS I u _).aemeasurable
        (Filter.Eventually.of_forall (rS_mem I u _))
  have hga : ∀ z, g z ∈ Set.Icc (-1 : ℝ) (-1 + 2) := by
    intro z
    have h1 := aS_mem I u z
    have h2 := rS_mem I u (I.kstar u) z
    simp only [Set.mem_Icc] at h1 h2 ⊢
    constructor <;> simp only [hg] <;> linarith
  have hset : {ω : Ω U K | c ≤ ∑ l ∈ S, ((I.A u l ω : ℝ) - (I.R u (I.kstar u) l ω : ℝ))} ⊆
      {ω : Ω U K | ω.2 ∈ {y | c + I.eps u * S.card ≤ ∑ l ∈ S,
        (g (y l) - ∫ z, g z ∂(seedLaw U K))}} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, A_eq, R_eq] at hω ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_const, hgI, nsmul_eq_mul]
    simp only [hg]
    linarith
  calc _ ≤ _ := measureReal_mono hset
    _ ≤ _ := P_real_le_seed I _
    _ ≤ _ := hoeffding_seed g hgm (-1) hga S hc

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open QueueBandit.QUCB

variable {U K : ℕ}

/-- One slot of `Q_u` while the queue stays positive. -/
theorem Q_step_le (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (j : ℕ) (ω : Ω U K)
    (hQ : A.Q I u (j + 1) ω ≠ 0) :
    (A.Q I u (j + 1) ω : ℤ) ≤ (A.Q I u j ω : ℤ) +
      ((I.A u (j + 1) ω : ℤ) - (I.R u (I.kstar u) (j + 1) ω : ℤ)) +
      ((explore (j + 1) ω : ℤ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k (j + 1) ω : ℤ)) := by
  classical
  have hQd : A.Q I u (j + 1) ω = A.Q I u j ω + I.A u (j + 1) ω - A.S I u (j + 1) ω := rfl
  set κ := (A.kappa I (j + 1) ω).1 u with hκ
  have hS : A.S I u (j + 1) ω = I.R u κ (j + 1) ω := rfl
  have hr1 : I.R u (I.kstar u) (j + 1) ω ≤ 1 := by unfold Instance.R; split_ifs <;> simp
  have hsum_nn : (0 : ℤ) ≤ ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u),
      (A.exploit I u k (j + 1) ω : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hinc : (A.Q I u (j + 1) ω : ℤ) ≤ (A.Q I u j ω : ℤ) + (I.A u (j + 1) ω : ℤ) -
      (A.S I u (j + 1) ω : ℤ) := by
    rw [hQd] at hQ ⊢
    omega
  have he0 : (0 : ℤ) ≤ (explore (U := U) (K := K) (j + 1) ω : ℤ) := Nat.cast_nonneg _
  by_cases hk : κ = I.kstar u
  · rw [hS, hk] at hinc
    linarith
  · have hs0 : (0 : ℤ) ≤ (A.S I u (j + 1) ω : ℤ) := Nat.cast_nonneg _
    have hr1' : (I.R u (I.kstar u) (j + 1) ω : ℤ) ≤ 1 := by exact_mod_cast hr1
    by_cases he : explore (U := U) (K := K) (j + 1) ω = 0
    · have hex : A.exploit I u κ (j + 1) ω = 1 := by
        unfold QUCBRule.exploit
        rw [if_pos ⟨he, rfl⟩]
      have hmem : κ ∈ Finset.univ.filter (fun k => k ≠ I.kstar u) := by simp [hk]
      have hle : (A.exploit I u κ (j + 1) ω : ℤ) ≤ ∑ k ∈ Finset.univ.filter
          (fun k => k ≠ I.kstar u), (A.exploit I u k (j + 1) ω : ℤ) :=
        Finset.single_le_sum (f := fun k => (A.exploit I u k (j + 1) ω : ℤ))
          (fun _ _ => Nat.cast_nonneg _) hmem
      rw [hex] at hle
      push_cast at hle
      linarith
    · have he1 : explore (U := U) (K := K) (j + 1) ω = 1 := by
        have : explore (U := U) (K := K) (j + 1) ω ≤ 1 := by unfold explore; split_ifs <;> simp
        omega
      rw [he1]
      push_cast
      linarith

/-- Over a window on which the queue never empties. -/
theorem Q_window_le (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (a b : ℕ) (hab : a ≤ b)
    (ω : Ω U K) (hpos : ∀ l, a < l → l ≤ b → A.Q I u l ω ≠ 0) :
    (A.Q I u b ω : ℤ) ≤ (A.Q I u a ω : ℤ) +
      ∑ l ∈ Finset.Ioc a b, ((I.A u l ω : ℤ) - (I.R u (I.kstar u) l ω : ℤ)) +
      ∑ l ∈ Finset.Ioc a b, ((explore l ω : ℤ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℤ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
    have h1 := ih (fun l hl1 hl2 => hpos l hl1 (by omega))
    have h2 := Q_step_le A I u n ω (hpos (n + 1) (by omega) le_rfl)
    linarith

/-- The defining properties of `B_u(t)`. -/
theorem B_spec (A : QUCBRule U K) (I : Instance U K) (u : Fin U) (t : ℕ) (ω : Ω U K) :
    A.B I u t ω ≤ t ∧ ∀ l, t - A.B I u t ω < l → l ≤ t → A.Q I u l ω ≠ 0 := by
  classical
  unfold QUCBRule.B
  split_ifs with h
  · have hs := Nat.find_spec h
    refine ⟨hs.1, ?_⟩
    intro l hl hlt hQ
    have hlt' : t - l < Nat.find h := by omega
    have := Nat.find_min h hlt'
    apply this
    refine ⟨by omega, ?_⟩
    rw [show t - (t - l) = l by omega]
    exact hQ
  · refine ⟨le_rfl, ?_⟩
    intro l _ hlt hQ
    exact h ⟨t - l, by omega, by rw [show t - (t - l) = l by omega]; exact hQ⟩

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-- On `ℰ₁ ∩ ℰ₂`, explore plus sub-optimal exploit over a late window is at most `K w`. -/
theorem window_EI_le (I : Instance U K) (A : QUCBRule U K) (β : ℝ) (u : Fin U) (t a b : ℕ)
    (ha : ⌊w β t⌋₊ ≤ a) (hb : b ≤ t) (ω : Ω U K) (h1 : ω ∈ A.E1 I β t)
    (h2 : ω ∈ E2 (U := U) (K := K) β t) :
    ∑ l ∈ Finset.Ioc a b, ((explore l ω : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ)) ≤
      K * w β t := by
  have hz : ∀ l ∈ Finset.Ioc a b,
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ) = 0 := by
    intro l hl
    have h1' := h1
    simp only [QUCBRule.E1, Set.mem_ofPred_eq] at h1'
    have hmem : l ∈ Finset.Ioc ⌊w β t⌋₊ t := by
      simp only [Finset.mem_Ioc] at hl ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l hmem
    have := (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun l hl => by rw [hz l hl, add_zero])]
  have h2' := h2
  simp only [E2, Set.mem_ofPred_eq] at h2'
  refine le_trans ?_ h2'
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
  · intro _ _ _; positivity

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open MeasureTheory ProbabilityTheory QueueBandit.QUCB

variable {U K : ℕ}

/-- On `ℰ₁`, explore plus sub-optimal exploit over a late sub-window `(c, b] ⊆ (a, b]` is at most
the explore count over `(a, b]`. -/
theorem window_EI_le_explore (I : Instance U K) (A : QUCBRule U K) (β : ℝ) (u : Fin U)
    (t a c b : ℕ) (ha : ⌊w β t⌋₊ ≤ a) (hac : a ≤ c) (hb : b ≤ t) (ω : Ω U K)
    (h1 : ω ∈ A.E1 I β t) :
    ∑ l ∈ Finset.Ioc c b, ((explore l ω : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ)) ≤
      ((∑ l ∈ Finset.Ioc a b, explore l ω : ℕ) : ℝ) := by
  have hz : ∀ l ∈ Finset.Ioc c b,
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ I.kstar u), (A.exploit I u k l ω : ℝ) = 0 := by
    intro l hl
    have h1' := h1
    simp only [QUCBRule.E1, Set.mem_ofPred_eq] at h1'
    have hmem : l ∈ Finset.Ioc ⌊w β t⌋₊ t := by
      simp only [Finset.mem_Ioc] at hl ⊢; omega
    have := (Finset.sum_eq_zero_iff.mp h1') l hmem
    have := (Finset.sum_eq_zero_iff.mp this) u (Finset.mem_univ u)
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun l hl => by rw [hz l hl, add_zero])]
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ioc] at hi ⊢; omega
  · intro _ _ _; positivity

/-- `log³ a − log³ c ≤ 3 log² a · (a − c)/c` for `1 ≤ c ≤ a`. -/
theorem log_cube_sub_le (a c : ℝ) (hc : 1 ≤ c) (hca : c ≤ a) :
    Real.log a ^ 3 - Real.log c ^ 3 ≤ 3 * Real.log a ^ 2 * ((a - c) / c) := by
  have hc0 : 0 < c := by linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hla : Real.log c ≤ Real.log a := Real.log_le_log hc0 hca
  have hd : Real.log a - Real.log c ≤ (a - c) / c := by
    rw [← Real.log_div (by linarith) hc0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < a / c from div_pos (by linarith) hc0)
    rw [sub_div, div_self hc0.ne'] ; linarith
  have hfac : Real.log a ^ 3 - Real.log c ^ 3 = (Real.log a - Real.log c) *
      (Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2) := by ring
  have hsq : Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2 ≤ 3 * Real.log a ^ 2 := by
    nlinarith
  have hsq0 : 0 ≤ Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2 := by
    have : 0 ≤ Real.log a * Real.log c := mul_nonneg (by linarith) hlc
    positivity
  have hd0 : 0 ≤ Real.log a - Real.log c := by linarith
  rw [hfac]
  calc (Real.log a - Real.log c) * (Real.log a ^ 2 + Real.log a * Real.log c + Real.log c ^ 2)
      ≤ ((a - c) / c) * (3 * Real.log a ^ 2) := mul_le_mul hd hsq hsq0 (le_trans hd0 hd)
    _ = _ := by ring

end QueueBandit.QUCB.SeedAux

namespace QueueBandit.QUCB.SeedAux

open QueueBandit.QUCB

/-- `log² x / x` is antitone on `[8, ∞)`. -/
theorem logsq_div_anti (x y : ℝ) (hx : 8 ≤ x) (hxy : x ≤ y) :
    Real.log y ^ 2 / y ≤ Real.log x ^ 2 / x := by
  have he : Real.exp 2 ≤ x := le_trans exp_two_le_eight hx
  have hmono := Real.log_div_sqrt_antitoneOn (Set.mem_Ici.mpr he)
    (Set.mem_Ici.mpr (he.trans hxy)) hxy
  simp only at hmono
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have h1 : (Real.log y / √y) ^ 2 ≤ (Real.log x / √x) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmono 2
  rwa [div_pow, div_pow, Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le] at h1

/-- `φ(i) = 3 log²(2i) / i`. -/
noncomputable def phiB (i : ℕ) : ℝ := 3 * Real.log (2 * (i : ℝ)) ^ 2 / i

theorem phiB_anti (i j : ℕ) (hi : 4 ≤ i) (hij : i ≤ j) : phiB j ≤ phiB i := by
  unfold phiB
  have hi' : (4 : ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h := logsq_div_anti (2 * i) (2 * j) (by linarith) (by linarith)
  have e1 : 3 * Real.log (2 * (i : ℝ)) ^ 2 / i = 6 * (Real.log (2 * i) ^ 2 / (2 * i)) := by
    field_simp; ring
  have e2 : 3 * Real.log (2 * (j : ℝ)) ^ 2 / j = 6 * (Real.log (2 * j) ^ 2 / (2 * j)) := by
    have : (0 : ℝ) < j := by linarith
    field_simp; ring
  rw [e1, e2]; linarith

theorem phiB_128_bounds : 0.72 ≤ phiB 128 ∧ phiB 128 ≤ 0.7209 := by
  have e : phiB 128 = 1.5 * Real.log 2 ^ 2 := by
    unfold phiB
    have : Real.log (2 * ((128 : ℕ) : ℝ)) = 8 * Real.log 2 := by
      rw [show (2 * ((128 : ℕ) : ℝ)) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
    rw [this]; ring
  rw [e]
  have h1 := log_two_gt
  have h2 := log_two_lt
  constructor <;> nlinarith

/-- Per-slot bound inside the block `(K(i−1), Ki]`. -/
theorem q_ge_block (K : ℕ) (hK : 2 ≤ K) (i j : ℕ) (hi : 5 ≤ i) (hj1 : K * (i - 1) < j)
    (hj2 : j ≤ K * i) : min 1 (phiB i) / K ≤ exploreProb K j / K := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  apply div_le_div_of_nonneg_right _ hK0.le
  unfold exploreProb
  apply min_le_min le_rfl
  have hj9 : 9 ≤ j := by
    have : K * 4 ≤ K * (i - 1) := Nat.mul_le_mul_left K (by omega)
    omega
  have hj' : (9 : ℝ) ≤ j := by exact_mod_cast hj9
  have hKi : (j : ℝ) ≤ K * i := by exact_mod_cast hj2
  have hi' : (5 : ℝ) ≤ i := by exact_mod_cast hi
  have hanti := logsq_div_anti j (K * i) (by linarith) hKi
  have hlog : Real.log (2 * i) ≤ Real.log (K * i) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hl0 : 0 ≤ Real.log (2 * (i : ℝ)) := Real.log_nonneg (by nlinarith)
  have hsq : Real.log (2 * (i : ℝ)) ^ 2 ≤ Real.log (K * i) ^ 2 := pow_le_pow_left₀ hl0 hlog 2
  have hi0 : (0 : ℝ) < i := by linarith
  have hj0 : (0 : ℝ) < j := by linarith
  unfold phiB
  calc 3 * Real.log (2 * (i : ℝ)) ^ 2 / i ≤ 3 * Real.log (K * i) ^ 2 / i := by gcongr
    _ = 3 * K * (Real.log (K * i) ^ 2 / (K * i)) := by field_simp
    _ ≤ 3 * K * (Real.log j ^ 2 / j) := by gcongr
    _ = 3 * K * Real.log j ^ 2 / j := by ring

theorem block_sum_ge (K : ℕ) (hK : 2 ≤ K) (i : ℕ) (hi : 5 ≤ i) :
    min 1 (phiB i) ≤ ∑ j ∈ Finset.Ioc (K * (i - 1)) (K * i), exploreProb K j / K := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hcard : (Finset.Ioc (K * (i - 1)) (K * i)).card = K := by
    rw [Nat.card_Ioc]
    have : K * i = K * (i - 1) + K := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  calc min 1 (phiB i) = ∑ _j ∈ Finset.Ioc (K * (i - 1)) (K * i), min 1 (phiB i) / K := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; field_simp
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
        simp only [Finset.mem_Ioc] at hj
        exact q_ge_block K hK i j hi hj.1 hj.2

/-- Regrouping slots `(4K, K I]` into blocks. -/
theorem sum_blocks (K : ℕ) (f : ℕ → ℝ) (I : ℕ) (hI : 4 ≤ I) :
    ∑ j ∈ Finset.Ioc (K * 4) (K * I), f j =
      ∑ i ∈ Finset.Ioc 4 I, ∑ j ∈ Finset.Ioc (K * (i - 1)) (K * i), f j := by
  induction I, hI using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ← ih]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_Ioc_consecutive _ (Nat.mul_le_mul_left K hn)
      (Nat.mul_le_mul_left K (Nat.le_succ n))]

/-- Lower telescoping. -/
theorem sum_Ioc_ge_telescope (g G : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ l, a < l → l ≤ b → G l - G (l - 1) ≤ g l) :
    G b - G a ≤ ∑ l ∈ Finset.Ioc a b, g l := by
  have := sum_Ioc_le_telescope (fun l => -g l) (fun l => -G l) a b hab
    (fun l h1 h2 => by have := h l h1 h2; linarith)
  simp only [Finset.sum_neg_distrib] at this
  linarith

/-- The sum of the per-matching explore probabilities over the first `n₀` slots. -/
theorem sum_q_lower (K : ℕ) (hK : 2 ≤ K) (n0 I0 : ℕ) (hI0 : K * I0 ≤ n0) (h127 : 127 ≤ I0) :
    88.56 + (127 / 128) * (Real.log (2 * (I0 : ℝ)) ^ 3 - 170.56) ≤
      ∑ j ∈ Finset.Icc 1 n0, exploreProb K j / K := by
  have hq0 : ∀ j, 0 ≤ exploreProb K j / K := fun j =>
    div_nonneg (exploreProb_nonneg K j) (Nat.cast_nonneg _)
  -- restrict to `(4K, K I₀]`
  have h1 : ∑ j ∈ Finset.Ioc (K * 4) (K * I0), exploreProb K j / K ≤
      ∑ j ∈ Finset.Icc 1 n0, exploreProb K j / K := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hj ⊢; omega
    · intro j _ _; exact hq0 j
  rw [sum_blocks K _ I0 (by omega)] at h1
  have h2 : ∑ i ∈ Finset.Ioc 4 I0, min 1 (phiB i) ≤
      ∑ i ∈ Finset.Ioc 4 I0, ∑ j ∈ Finset.Ioc (K * (i - 1)) (K * i), exploreProb K j / K :=
    Finset.sum_le_sum fun i hi => block_sum_ge K hK i (by simp only [Finset.mem_Ioc] at hi; omega)
  rw [← Finset.sum_Ioc_consecutive _ (show 4 ≤ 127 by norm_num) h127] at h2
  obtain ⟨hp1, hp2⟩ := phiB_128_bounds
  -- the first 123 blocks
  have hA : 88.56 ≤ ∑ i ∈ Finset.Ioc 4 127, min 1 (phiB i) := by
    calc (88.56 : ℝ) = ∑ _i ∈ Finset.Ioc 4 127, (0.72 : ℝ) := by simp; norm_num
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
          simp only [Finset.mem_Ioc] at hi
          exact le_min (by norm_num) (hp1.trans (phiB_anti i 128 (by omega) (by omega)))
  -- the remaining blocks, by telescoping
  have hB : (127 / 128) * (Real.log (2 * (I0 : ℝ)) ^ 3 - Real.log (2 * ((127 : ℕ) : ℝ)) ^ 3) ≤
      ∑ i ∈ Finset.Ioc 127 I0, min 1 (phiB i) := by
    have := sum_Ioc_ge_telescope (fun i => min 1 (phiB i))
      (fun i => (127 / 128) * Real.log (2 * (i : ℝ)) ^ 3) 127 I0 h127 (fun i hi1 hi2 => by
        have hi' : (128 : ℝ) ≤ i := by exact_mod_cast hi1
        have hc : (((i - 1 : ℕ)) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hc]
        have hd := log_cube_sub_le (2 * i) (2 * (i - 1)) (by linarith) (by linarith)
        have hph : phiB i ≤ 0.7209 := (phiB_anti 128 i (by norm_num) (by omega)).trans hp2
        rw [min_eq_right (by linarith)]
        unfold phiB
        have hi0 : (0 : ℝ) < i := by linarith
        have e : 3 * Real.log (2 * (i : ℝ)) ^ 2 * ((2 * i - 2 * (i - 1)) / (2 * (i - 1))) =
            3 * Real.log (2 * i) ^ 2 / (i - 1) := by field_simp; ring
        rw [e] at hd
        have hL0 : 0 ≤ 3 * Real.log (2 * (i : ℝ)) ^ 2 := by positivity
        have hfr : (127 / 128) * (3 * Real.log (2 * (i : ℝ)) ^ 2 / (i - 1)) ≤
            3 * Real.log (2 * (i : ℝ)) ^ 2 / i := by
          rw [show (127 / 128 : ℝ) * (3 * Real.log (2 * (i : ℝ)) ^ 2 / (i - 1)) =
              3 * Real.log (2 * (i : ℝ)) ^ 2 * (127 / (128 * (i - 1))) by
                have : (i : ℝ) - 1 ≠ 0 := by linarith
                field_simp,
            show 3 * Real.log (2 * (i : ℝ)) ^ 2 / i = 3 * Real.log (2 * (i : ℝ)) ^ 2 * (1 / i) by ring]
          apply mul_le_mul_of_nonneg_left _ hL0
          rw [div_le_div_iff₀ (by linarith) hi0]
          linarith
        have := mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ 127 / 128 by norm_num)
        linarith)
    linarith
  have hlog : Real.log (2 * ((127 : ℕ) : ℝ)) ^ 3 ≤ 170.56 := by
    have h256 : Real.log (2 * ((127 : ℕ) : ℝ)) ≤ 8 * Real.log 2 := by
      have e : 8 * Real.log 2 = Real.log (2 ^ 8) := by rw [Real.log_pow]; norm_num
      rw [e]; apply Real.log_le_log (by norm_num); norm_num
    have hl0 : 0 ≤ Real.log (2 * ((127 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 := log_two_lt
    have h8 : 8 * Real.log 2 < 5.5456 := by linarith
    have : Real.log (2 * ((127 : ℕ) : ℝ)) ≤ 5.5456 := h256.trans h8.le
    calc Real.log (2 * ((127 : ℕ) : ℝ)) ^ 3 ≤ 5.5456 ^ 3 := pow_le_pow_left₀ hl0 this 3
      _ ≤ 170.56 := by norm_num
  linarith

end QueueBandit.QUCB.SeedAux

set_option maxHeartbeats 1000000 in
open MeasureTheory ProbabilityTheory QueueBandit.QUCB QueueBandit.QUCB.SeedAux in
theorem solution {U K : ℕ} (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K)
    (A : QUCBRule U K) (β : ℝ) (hβ : 1 < β) (u : Fin U) (t : ℕ) (ht : 5800 ≤ t)
    (hΔ : Real.exp (4 / (I.gap ^ 2 * (1 - 1 / β) ^ 3)) ≤ t)
    (hw : 2 / I.eps u ≤ w β t / Real.log t) (hv : I.v β u t + I.vPrime β u t ≤ (t : ℝ) / 2) :
    I.P.real (A.E1late I β t)ᶜ ≤ (U : ℝ) * K / (6 * (t : ℝ) ^ 3) := by
  have : NeZero K := ⟨by omega⟩
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hU1 : (1 : ℝ) ≤ U := by have : 1 ≤ U := Fin.pos_iff_nonempty.mpr ⟨u⟩; exact_mod_cast this
  have htR : (5800 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  set L := Real.log t with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set γ := 1 - 1 / β with hγ
  have hβ0 : 0 < β := by linarith
  have hγ0 : 0 < γ := by
    have : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ
    linarith
  set Δ := I.gap with hΔdef
  have hΔ0 : 0 < Δ := gap_pos I u hK
  have hΔ1 : Δ ≤ 1 := gap_le_one I u hK
  have hwdef : w β t = (t : ℝ) ^ γ := rfl
  have hw0 : 0 ≤ w β t := by rw [hwdef]; positivity
  have hwpos : 0 < w β t := by rw [hwdef]; positivity
  set g := Real.log (w β t) with hgdef
  have hgγ : g = γ * L := by rw [hgdef, hwdef, Real.log_rpow htpos]
  have hg0 : 0 ≤ g := by rw [hgγ]; positivity
  have hwexp : w β t = Real.exp g := (Real.exp_log hwpos).symm
  -- from `hΔ`
  have h4 : 4 / (Δ ^ 2 * γ ^ 3) ≤ L := (Real.le_log_iff_exp_le htpos).mpr hΔ
  have hden : 0 < Δ ^ 2 * γ ^ 3 := by positivity
  have h4' : 4 ≤ L * (Δ ^ 2 * γ ^ 3) := by rwa [div_le_iff₀ hden] at h4
  have hgL : 4 * L ^ 2 ≤ g ^ 3 * Δ ^ 2 := by
    rw [hgγ]
    have : (γ * L) ^ 3 * Δ ^ 2 = L ^ 2 * (L * (Δ ^ 2 * γ ^ 3)) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h4' (sq_nonneg L)
    linarith
  have hg3 : 4 * L ^ 2 ≤ g ^ 3 := by
    have : g ^ 3 * Δ ^ 2 ≤ g ^ 3 := by
      have : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ0.le hΔ1
      exact mul_le_of_le_one_right (by positivity) this
    linarith
  -- from `hv`
  have heps := eps_pos' I u
  have heps1 := eps_le_one' I u
  have hv'0 : 0 ≤ I.vPrime β u t := mul_nonneg (div_nonneg (by positivity) heps.le) hw0
  have hv0 : 0 ≤ I.v β u t := by
    unfold Instance.v
    exact add_nonneg (mul_nonneg (by positivity) hL0.le)
      (mul_nonneg (div_nonneg (by positivity) heps.le)
        (div_nonneg (mul_nonneg hv'0 (sq_nonneg _)) htpos.le))
  have hv'le : I.vPrime β u t ≤ t / 2 := by linarith
  have h6K : 6 * K * w β t ≤ I.vPrime β u t := by
    unfold Instance.vPrime
    apply mul_le_mul_of_nonneg_right _ hw0
    rw [le_div_iff₀ heps]
    have : 0 ≤ (6 : ℝ) * K := by positivity
    exact mul_le_of_le_one_right this heps1
  have hKw : K * w β t ≤ t / 12 := by linarith
  have h2w := mul_le_mul_of_nonneg_right hKr hw0
  have h24 : 24 * w β t ≤ t := by linarith
  have hgL3 : g ≤ L - 3 := by
    have : g ≤ Real.log ((t : ℝ) / 24) := Real.log_le_log hwpos (by linarith)
    rw [Real.log_div (by positivity) (by norm_num)] at this
    linarith [log_24_ge]
  have hL : 10.5 ≤ L := L_ge L g hg0 hgL3 hg3
  have hg7 : 7 ≤ g := by
    have h343 : (7 : ℝ) ^ 3 ≤ g ^ 3 := by
      have : (10.5 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
      norm_num at this ⊢; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hg0 h343
  have hw1000 : 1000 ≤ w β t := by
    rw [hwexp]; exact exp_seven_ge.trans (Real.exp_le_exp.mpr hg7)
  -- the late window start
  set n0 := lateStart K β t with hn0def
  have hKw0 : 0 ≤ ((K : ℝ) - 1) * w β t := mul_nonneg (by linarith) hw0
  have hn0le : (n0 : ℝ) ≤ ((K : ℝ) - 1) * w β t := Nat.floor_le hKw0
  have hn0gt : ((K : ℝ) - 1) * w β t < n0 + 1 := Nat.lt_floor_add_one _
  have hn0t : n0 < t := by
    have : (n0 : ℝ) < t := by
      have e : ((K : ℝ) - 1) * w β t = K * w β t - w β t := by ring
      linarith
    exact_mod_cast this
  set I0 := n0 / K with hI0
  have hKI0 : K * I0 ≤ n0 := by rw [mul_comm]; exact Nat.div_mul_le_self n0 K
  have hI0lt : n0 < K * (I0 + 1) := by
    have := Nat.lt_div_mul_add (a := n0) (b := K) (by omega)
    calc n0 < n0 / K * K + K := this
      _ = K * (I0 + 1) := by rw [hI0]; ring
  have h2I0 : w β t - 3 < 2 * (I0 : ℝ) := by
    have h1 : ((n0 : ℕ) : ℝ) < K * ((I0 : ℝ) + 1) := by exact_mod_cast hI0lt
    have e1 : ((K : ℝ) - 1) * w β t = K * w β t - w β t := by ring
    have e2 : (K : ℝ) * ((I0 : ℝ) + 1) = K * I0 + K := by ring
    have e3 : (K : ℝ) * (w β t - 3 - 2 * I0) = K * w β t - 3 * K - 2 * (K * I0) := by ring
    have h5 : (K : ℝ) * (w β t - 3 - 2 * I0) < K * 0 := by
      rw [e3, mul_zero]; linarith
    have := lt_of_mul_lt_mul_left h5 (by positivity)
    linarith
  have h127 : 127 ≤ I0 := by
    have : (127 : ℝ) ≤ I0 := by linarith
    exact_mod_cast this
  have hG : g - 0.01 ≤ Real.log (2 * (I0 : ℝ)) := by
    have hw3 : 0 < w β t - 3 := by linarith
    have h1 : Real.log (w β t - 3) ≤ Real.log (2 * (I0 : ℝ)) := Real.log_le_log hw3 h2I0.le
    have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < (w β t - 3) / w β t by positivity)
    rw [Real.log_div hw3.ne' hwpos.ne', inv_div] at h2
    have h3 : 1 - w β t / (w β t - 3) = -(3 / (w β t - 3)) := by field_simp; ring
    have h4 : 3 / (w β t - 3) ≤ 0.01 := by rw [div_le_iff₀ hw3]; linarith
    linarith
  -- the exploration mass
  have hm := sum_q_lower K hK n0 I0 hKI0 h127
  -- the three bad events
  set s0 : ℝ := 1.5 * L ^ 2 / Δ ^ 2 with hs0def
  have hs0 : 0 ≤ s0 := by positivity
  have hgap : ∀ u' k, k ≠ I.kstar u' → I.mu u' k + Δ ≤ I.muStar u' := fun u' k hk => by
    have := gap_le I u' k hk; linarith
  have hb : ∀ n (s : ℕ), n < t → s0 < s →
      √(Real.log ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (s : ℝ))) ≤ 0.58 * Δ := by
    intro n s hn hs
    have hsR : 0 < (s : ℝ) := hs0.trans_lt hs
    have hl0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by simp)
    have hlL : Real.log ((n + 1 : ℕ) : ℝ) ≤ L :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show n + 1 ≤ t by omega))
    have hsq : Real.log ((n + 1 : ℕ) : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hl0 hlL 2
    have hkey : Real.log ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (s : ℝ)) ≤ (0.58 * Δ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hs' : 1.5 * L ^ 2 / Δ ^ 2 < s := hs0def ▸ hs
      have h1 : 1.5 * L ^ 2 < s * Δ ^ 2 := (div_lt_iff₀ (by positivity)).mp hs'
      have e : (0.58 * Δ) ^ 2 * (2 * (s : ℝ)) = 0.6728 * ((s : ℝ) * Δ ^ 2) := by ring
      rw [e]
      have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
      linarith only [h1, hsq, hL2]
    calc √(Real.log ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * (s : ℝ))) ≤ √((0.58 * Δ) ^ 2) :=
          Real.sqrt_le_sqrt hkey
      _ = 0.58 * Δ := Real.sqrt_sq (by positivity)
  have hincl := E1late_compl_sub A I β t s0 Δ hs0 hgap hb
  have hlog : ∀ n : ℕ, n0 ≤ n → g ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    apply Real.log_le_log hwpos
    have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have : w β t ≤ ((K : ℝ) - 1) * w β t := le_mul_of_one_le_left hw0 (by linarith)
    linarith
  have P6 := P_badCount A I n0 s0
  have P8 := P_badSub A I n0 t s0 Δ hs0 hΔ0.le
  have P7 := P_badOpt A I n0 t g hg0 hlog
  -- numerics
  have hc : 0.632 ≤ 1 - Real.exp (-1) := by linarith [exp_neg_one_le]
  have e6 : Real.exp (1 * s0 - (1 - Real.exp (-1)) *
      ∑ j ∈ Finset.Icc 1 n0, exploreProb K j / K) ≤ 1 / (32 * (t : ℝ) ^ 3) := by
    apply exp_le_inv32 _ htpos 3
    have := num_a g L Δ _ _ _ hg7 hL hgL hΔ0 hΔ1 hG hm hc
    push_cast; linarith
  have e8 : Real.exp (-(0.3528 * s0 * Δ ^ 2)) ≤ 1 / (32 * (t : ℝ) ^ 5) := by
    apply exp_le_inv32 _ htpos 5
    have e : 0.3528 * s0 * Δ ^ 2 = 0.5292 * L ^ 2 := by
      rw [hs0def]; field_simp; ring
    rw [e]
    have := num_b L hL
    push_cast; linarith
  have e7 : Real.exp (-g ^ 2) ≤ 1 / (32 * (t : ℝ) ^ 5) := by
    apply exp_le_inv32 _ htpos 5
    have := num_c g L hL hg0 hg3
    push_cast; linarith
  have ht5 : (t : ℝ) * (t * (1 / (32 * (t : ℝ) ^ 5))) = 1 / (32 * (t : ℝ) ^ 3) := by
    field_simp
  have hUK : (U : ℝ) ≤ U * K := le_mul_of_one_le_right (by positivity) (by linarith)
  have hunion : I.P.real (A.E1late I β t)ᶜ ≤ I.P.real (badCount A I n0 s0) +
      I.P.real (badSub A I n0 t s0 Δ) + I.P.real (badOpt A I n0 t) := by
    refine (measureReal_mono hincl (measure_ne_top _ _)).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    linarith [measureReal_union_le (μ := I.P) (badCount A I n0 s0) (badSub A I n0 t s0 Δ)]
  have hT : 0 < (t : ℝ) ^ 3 := by positivity
  have b6 : I.P.real (badCount A I n0 s0) ≤ U * (K * (1 / (32 * (t : ℝ) ^ 3))) := by
    refine P6.trans ?_
    gcongr
  have b8 : I.P.real (badSub A I n0 t s0 Δ) ≤ U * (K * (1 / (32 * (t : ℝ) ^ 3))) := by
    refine P8.trans ?_
    rw [← ht5]
    gcongr
  have b7 : I.P.real (badOpt A I n0 t) ≤ U * (1 / (32 * (t : ℝ) ^ 3)) := by
    refine P7.trans ?_
    rw [← ht5]
    gcongr
  have hfin : (U : ℝ) * (K * (1 / (32 * (t : ℝ) ^ 3))) + U * (K * (1 / (32 * (t : ℝ) ^ 3))) +
      U * (1 / (32 * (t : ℝ) ^ 3)) ≤ (U : ℝ) * K / (6 * (t : ℝ) ^ 3) := by
    have e1 : (U : ℝ) * (K * (1 / (32 * (t : ℝ) ^ 3))) = U * K / 32 * (1 / (t : ℝ) ^ 3) := by
      field_simp
    have e2 : (U : ℝ) * (1 / (32 * (t : ℝ) ^ 3)) = U / 32 * (1 / (t : ℝ) ^ 3) := by field_simp
    have e3 : (U : ℝ) * K / (6 * (t : ℝ) ^ 3) = U * K / 6 * (1 / (t : ℝ) ^ 3) := by field_simp
    rw [e1, e2, e3]
    have hT1 : 0 < 1 / (t : ℝ) ^ 3 := by positivity
    calc (U : ℝ) * K / 32 * (1 / (t : ℝ) ^ 3) + U * K / 32 * (1 / (t : ℝ) ^ 3) +
          U / 32 * (1 / (t : ℝ) ^ 3) = (U * K / 32 + U * K / 32 + U / 32) * (1 / (t : ℝ) ^ 3) := by
            ring
      _ ≤ (U * K / 6) * (1 / (t : ℝ) ^ 3) := by
          apply mul_le_mul_of_nonneg_right _ hT1.le
          have : (0 : ℝ) ≤ U * K := by positivity
          linarith
  linarith only [hunion, b6, b8, b7, hfin]
