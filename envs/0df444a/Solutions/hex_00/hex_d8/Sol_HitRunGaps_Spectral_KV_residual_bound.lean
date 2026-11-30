-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.residual_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:15.713527+00:00
-- url     : https://prove2.me/submissions/ff4bcb6b-2347-4703-a9ce-d0f0bb0c26b4

import Theorems.hex_51.hex_0b.Thm_HitRunGaps_Spectral_KV_smooth_ipi
import Theorems.hex_61.hex_b1.Thm_HitRunGaps_Spectral_KV_smooth_weighted_ibp
import Theorems.hex_fb.hex_b6.Thm_HitRunGaps_Spectral_KV_mollify_gradEqDiv
import Theorems.hex_d1.hex_89.Thm_MeasureTheory_tendsto_eLpNorm_sub_normed_convolution

open MeasureTheory Filter
open scoped Convolution Topology
noncomputable section

namespace KVAux_residual
open HitRunGaps.Spectral HitRunGaps.Spectral.KV

variable {n : ℕ} {K : Set (Space n)} {c : Space n} {r : ℝ}

lemma ball_sub (hr : 0 < r) (hball : Metric.ball c r ⊆ K) :
    Metric.ball (0 : Space n) r ⊆ (fun x => x - c) '' K := by
  intro v hv
  refine ⟨v + c, hball ?_, by simp⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hv

lemma absorb (hr : 0 < r) (hball : Metric.ball c r ⊆ K) :
    Absorbent ℝ ((fun x => x - c) '' K) :=
  (absorbent_ball_zero hr).mono (ball_sub hr hball)

lemma conv_sub (hconv : Convex ℝ K) : Convex ℝ ((fun x => x - c) '' K) := by
  have h := hconv.translate (-c)
  have e : (fun x : Space n => x - c) = (fun x => -c + x) := by funext x; abel
  rw [e]; exact h

lemma g_le (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (y : Space n) :
    gaugeAt K c y ≤ ‖y - c‖ / r := by
  unfold gaugeAt
  have := gauge_mono (absorbent_ball_zero hr) (ball_sub hr hball) (y - c)
  rwa [gauge_ball hr.le] at this

lemma g_nn (y : Space n) : 0 ≤ gaugeAt K c y := gauge_nonneg _

lemma g_lip (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (y y' : Space n) :
    gaugeAt K c y ≤ gaugeAt K c y' + ‖y - y'‖ / r := by
  unfold gaugeAt
  have h1 := gauge_add_le (conv_sub (c := c) hconv) (absorb hr hball) (y' - c) (y - y')
  have h2 := gauge_mono (absorbent_ball_zero hr) (ball_sub hr hball) (y - y')
  rw [gauge_ball hr.le] at h2
  have : y' - c + (y - y') = y - c := by abel
  rw [this] at h1
  linarith

lemma g_mem (hopen : IsOpen K) (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K)
    (y : Space n) : y ∈ K ↔ gaugeAt K c y < 1 := by
  have hS : IsOpen ((fun x => x - c) '' K) := by
    have := hopen.preimage (continuous_add_const c)
    convert this using 1
    ext v; simp [sub_eq_iff_eq_add]
  have h0 : (0 : Space n) ∈ (fun x => x - c) '' K := ball_sub hr hball (Metric.mem_ball_self hr)
  have := gauge_lt_one_eq_self_of_isOpen (conv_sub (c := c) hconv) h0 hS
  unfold gaugeAt
  have key : y - c ∈ {x | gauge ((fun x => x - c) '' K) x < 1} ↔ y - c ∈ (fun x => x - c) '' K := by
    rw [this]
  simp only [Set.mem_setOf_eq] at key
  rw [key]; simp

lemma g_cont (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K) :
    Continuous (gaugeAt K c) := by
  have hL : LipschitzWith (Real.toNNReal (1 / r)) (gaugeAt K c) := by
    apply LipschitzWith.of_le_add_mul
    intro x y
    have := g_lip hconv hr hball x y
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    linarith [show ‖x - y‖ / r = 1 / r * ‖x - y‖ by ring]
  exact hL.continuous


/-- the standard bump with outer radius `η` -/
def bump (η : ℝ) (hη : 0 < η) : ContDiffBump (0 : Space n) :=
  ⟨η / 2, η, by positivity, by linarith⟩

lemma bump_rOut (η : ℝ) (hη : 0 < η) : (bump (n := n) η hη).rOut = η := rfl

/-- mollified function -/
def moll (ψ : ContDiffBump (0 : Space n)) (f : Space n → ℝ) : Space n → ℝ :=
  ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

lemma moll_contDiff (ψ : ContDiffBump (0 : Space n)) {f : Space n → ℝ}
    (hf : LocallyIntegrable f volume) (k : ℕ∞) : ContDiff ℝ k (moll ψ f) :=
  HasCompactSupport.contDiff_convolution_left _ ψ.hasCompactSupport_normed ψ.contDiff_normed hf

lemma moll_apply (ψ : ContDiffBump (0 : Space n)) (f : Space n → ℝ) (x : Space n) :
    moll ψ f x = ∫ t, ψ.normed volume t * f (x - t) := by
  simp [moll, convolution_def]

lemma moll_integrable (ψ : ContDiffBump (0 : Space n)) {f : Space n → ℝ} (hf : Continuous f)
    (x : Space n) : Integrable (fun t => ψ.normed volume t * f (x - t)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ψ.continuous_normed.mul (hf.comp (continuous_const.sub continuous_id))
  · exact ψ.hasCompactSupport_normed.mul_right

lemma pm_close (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K)
    (η : ℝ) (hη : 0 < η) (x : Space n) :
    |moll (bump η hη) (gaugeAt K c) x - gaugeAt K c x| ≤ η / r := by
  have := ContDiffBump.dist_normed_convolution_le (μ := volume) (φ := bump (n := n) η hη)
    (x₀ := x) (ε := η / r) (g_cont hconv hr hball).aestronglyMeasurable (by
      intro y hy
      rw [Metric.mem_ball, bump_rOut] at hy
      rw [Real.dist_eq, abs_le]
      have h1 := g_lip hconv hr hball y x
      have h2 := g_lip hconv hr hball x y
      rw [← dist_eq_norm] at h1 h2
      rw [dist_comm] at h2
      have : dist y x / r ≤ η / r := div_le_div_of_nonneg_right hy.le hr.le
      constructor <;> linarith)
  rwa [Real.dist_eq] at this

lemma pm_lip (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K)
    (ψ : ContDiffBump (0 : Space n)) (x x' : Space n) :
    ‖moll ψ (gaugeAt K c) x - moll ψ (gaugeAt K c) x'‖ ≤ ‖x - x'‖ / r := by
  have hc := g_cont hconv hr hball
  rw [moll_apply, moll_apply, ← integral_sub (moll_integrable ψ hc x) (moll_integrable ψ hc x')]
  have hint : Integrable (fun t => ψ.normed volume t * (‖x - x'‖ / r)) :=
    (ψ.integrable_normed).mul_const _
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun t => ?_)).trans ?_
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (ψ.nonneg_normed t)]
    apply mul_le_mul_of_nonneg_left _ (ψ.nonneg_normed t)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := g_lip hconv hr hball (x - t) (x' - t)
    have h2 := g_lip hconv hr hball (x' - t) (x - t)
    have e1 : x - t - (x' - t) = x - x' := by abel
    have e2 : ‖x' - t - (x - t)‖ = ‖x - x'‖ := by rw [← norm_neg]; congr 1; abel
    rw [e1] at h1; rw [e2] at h2
    constructor <;> linarith
  · rw [integral_mul_const, ψ.integral_normed, one_mul]

lemma pm_fderiv (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K)
    (ψ : ContDiffBump (0 : Space n)) (x : Space n) :
    ‖fderiv ℝ (moll ψ (gaugeAt K c)) x‖ ≤ 1 / r := by
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  refine Filter.Eventually.of_forall fun y => ?_
  have := pm_lip hconv hr hball ψ y x
  linarith [show ‖y - x‖ / r = 1 / r * ‖y - x‖ by ring]


lemma ind_memLp (hopen : IsOpen K) (f : L2 K) : MemLp (K.indicator fun y => f y) 2 volume :=
  (memLp_indicator_iff_restrict hopen.measurableSet).2 (Lp.memLp f)

lemma ind_locInt (hopen : IsOpen K) (f : L2 K) : LocallyIntegrable (K.indicator fun y => f y) volume :=
  (ind_memLp hopen f).locallyIntegrable (by norm_num)

lemma ind_hcs (hbdd : Bornology.IsBounded K) (f : L2 K) :
    HasCompactSupport (K.indicator fun y => f y) := by
  apply HasCompactSupport.intro hbdd.isCompact_closure
  intro x hx
  exact Set.indicator_of_notMem (fun h => hx (subset_closure h)) _

lemma moll_hcs (ψ : ContDiffBump (0 : Space n)) {f : Space n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (moll ψ f) :=
  HasCompactSupport.convolution _ ψ.hasCompactSupport_normed hf

lemma moll_neg (ψ : ContDiffBump (0 : Space n)) (f : Space n → ℝ) :
    moll ψ (-f) = -moll ψ f := by
  funext x
  simp only [moll_apply, Pi.neg_apply, mul_neg, integral_neg]

lemma moll_congr (ψ : ContDiffBump (0 : Space n)) {f g : Space n → ℝ} (hfg : f =ᵐ[volume] g) :
    moll ψ f = moll ψ g := by
  unfold moll
  exact convolution_congr _ (Filter.EventuallyEq.refl _ _) hfg

lemma Gm_antisym (hopen : IsOpen K) (ψ : ContDiffBump (0 : Space n)) (G : Fin n → Fin n → L2 K)
    (hG : ∀ i j, G i j = -G j i) (i j : Fin n) :
    moll ψ (K.indicator fun y => G i j y) = -moll ψ (K.indicator fun y => G j i y) := by
  rw [← moll_neg]
  apply moll_congr
  have h1 : (fun y => (G i j : Space n → ℝ) y) =ᵐ[volume.restrict K] fun y => -(G j i y) := by
    rw [hG i j]; exact Lp.coeFn_neg _
  have h2 := (ae_restrict_iff' hopen.measurableSet).1 h1
  filter_upwards [h2] with x hx
  by_cases hk : x ∈ K
  · simp [Set.indicator_of_mem hk, hx hk]
  · simp [Set.indicator_of_notMem hk]


lemma moll_cont (hopen : IsOpen K) (ψ : ContDiffBump (0 : Space n)) (f : L2 K) :
    Continuous (moll ψ (K.indicator fun y => f y)) :=
  (moll_contDiff ψ (ind_locInt hopen f) 0).continuous

/-- antisymmetric energy density of the mollified field -/
def Fm (ψ : ContDiffBump (0 : Space n)) (G : Fin n → Fin n → L2 K) (x : Space n) : ℝ :=
  ∑ i, ∑ j, if i < j then (moll ψ (K.indicator fun y => G i j y) x) ^ 2 else 0

lemma Fm_cont (hopen : IsOpen K) (ψ : ContDiffBump (0 : Space n)) (G : Fin n → Fin n → L2 K) :
    Continuous (Fm ψ G) := by
  unfold Fm
  refine continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ => ?_))
  split_ifs
  · exact (moll_cont hopen ψ (G i j)).pow 2
  · exact continuous_const

lemma Fm_nn (ψ : ContDiffBump (0 : Space n)) (G : Fin n → Fin n → L2 K) (x : Space n) :
    0 ≤ Fm ψ G x := by
  unfold Fm
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  split_ifs <;> positivity

lemma Fm_hcs (hbdd : Bornology.IsBounded K) (ψ : ContDiffBump (0 : Space n))
    (G : Fin n → Fin n → L2 K) : HasCompactSupport (Fm ψ G) := by
  have hc : ∀ i j, IsCompact (tsupport (moll ψ (K.indicator fun y => G i j y))) :=
    fun i j => moll_hcs ψ (ind_hcs hbdd (G i j))
  apply HasCompactSupport.intro (isCompact_iUnion fun i => isCompact_iUnion fun j => hc i j)
  intro x hx
  simp only [Set.mem_iUnion, not_exists] at hx
  unfold Fm
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
  rw [image_eq_zero_of_notMem_tsupport (hx i j)]
  simp

lemma Fm_int (hopen : IsOpen K) (hbdd : Bornology.IsBounded K) (ψ : ContDiffBump (0 : Space n))
    (G : Fin n → Fin n → L2 K) : Integrable (Fm ψ G) :=
  (Fm_cont hopen ψ G).integrable_of_hasCompactSupport (Fm_hcs hbdd ψ G)


lemma step_eps (hn : 1 ≤ n) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P)
    (h : L2 K) (G : Fin n → Fin n → L2 K) (hG : ∀ i j, G i j = -G j i)
    (heq : GradEqDiv h G) {s η : ℝ} (hs0 : 0 < s) (hη : 0 < η) (ψ : ContDiffBump (0 : Space n))
    (hsum : s + 2 * (η / r) + ψ.rOut / r ≤ 1) :
    ∃ z : ℝ, ∫ y in {y | gaugeAt K c y < s}, (moll ψ (K.indicator fun y => h y) y - z) ^ 2 ≤
      (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) * (4 * (1 / r) ^ 2 * ∫ x, Fm ψ G x) := by
  set p := gaugeAt K c with hp
  set q := moll (bump η hη) p with hq
  set hm := moll ψ (K.indicator fun y => h y) with hhm
  set σ1 := s + η / r with hσ1
  set a : Space n → ℝ := fun x => σ1 - q x with ha
  have hpc : Continuous p := g_cont hconv hr hball
  have hqd : ContDiff ℝ 1 q := moll_contDiff _ hpc.locallyIntegrable 1
  have had : ContDiff ℝ 1 a := contDiff_const.sub hqd
  have hac : Continuous a := had.continuous
  have hclose : ∀ x, |q x - p x| ≤ η / r := pm_close hconv hr hball η hη
  have hεr : 0 < ψ.rOut / r := div_pos ψ.rOut_pos hr
  have hΛ : ∀ x, ‖fderiv ℝ a x‖ ≤ 1 / r := by
    intro x
    rw [ha, fderiv_const_sub, norm_neg]
    exact pm_fderiv hconv hr hball _ x
  have hsubK : {x | 0 ≤ a x} ⊆ K := by
    intro x hx
    simp only [Set.mem_setOf_eq, ha] at hx
    rw [g_mem hopen hconv hr hball]
    have := hclose x; rw [abs_le] at this
    linarith
  have hcpt : IsCompact {x | 0 ≤ a x} :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_const hac) (hbdd.subset hsubK)
  have hheq : ∀ x, 0 < a x → ∀ i, HunterPDE.Shared.partialDeriv hm i x =
      ∑ j, HunterPDE.Shared.partialDeriv (moll ψ (K.indicator fun y => G i j y)) j x := by
    intro x hx i
    apply mollify_gradEqDiv hopen hbdd h G heq ψ _ i
    intro z hz
    rw [g_mem hopen hconv hr hball]
    have h1 := g_lip hconv hr hball z x
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h2 : ‖z - x‖ / r ≤ ψ.rOut / r := div_le_div_of_nonneg_right hz hr.le
    have := hclose x; rw [abs_le] at this
    simp only [ha] at hx
    linarith
  have hhd : ContDiff ℝ 2 hm := moll_contDiff ψ (ind_locInt hopen h) 2
  have hGd : ∀ i j, ContDiff ℝ 1 (moll ψ (K.indicator fun y => G i j y)) :=
    fun i j => moll_contDiff ψ (ind_locInt hopen (G i j)) 1
  have hibp := smooth_weighted_ibp hm (fun i j => moll ψ (K.indicator fun y => G i j y)) hhd hGd
    (Gm_antisym hopen ψ G hG) a had hΛ hcpt hheq
  have hR : ∫ x in {x | 0 < a x}, Fm ψ G x ≤ ∫ x, Fm ψ G x :=
    setIntegral_le_integral (Fm_int hopen hbdd ψ G) (Eventually.of_forall (Fm_nn ψ G))
  have hDc : Continuous (fun x => ‖fderiv ℝ hm x‖ ^ 2) :=
    (hhd.continuous_fderiv (by norm_num)).norm.pow 2
  set g : Space n → ℝ := fun x => (max (a x) 0) ^ 2 * ‖fderiv ℝ hm x‖ ^ 2 with hg
  have hgc : Continuous g := ((hac.max continuous_const).pow 2).mul hDc
  have hgs : HasCompactSupport g := by
    apply HasCompactSupport.intro hcpt
    intro x hx
    simp only [Set.mem_setOf_eq, not_le] at hx
    simp [hg, max_eq_right hx.le]
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hS : MeasurableSet {y | p y < s} := (isOpen_lt hpc continuous_const).measurableSet
  have hfg : ∀ y ∈ {y | p y < s}, (s - p y) ^ 2 * ‖fderiv ℝ hm y‖ ^ 2 ≤ g y := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    have := hclose y; rw [abs_le] at this
    have h1 : s - p y ≤ max (a y) 0 := le_max_of_le_left (by simp only [ha]; linarith)
    have h2 : 0 ≤ s - p y := by linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 h1 2) (by positivity)
  have hfi : IntegrableOn (fun y => (s - p y) ^ 2 * ‖fderiv ℝ hm y‖ ^ 2) {y | p y < s} := by
    refine Integrable.mono' hgi.integrableOn ?_ ?_
    · exact (((continuous_const.sub hpc).pow 2).mul hDc).aestronglyMeasurable
    · refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun y hy => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hfg y hy
  have hL : ∫ y in {y | p y < s}, (s - p y) ^ 2 * ‖fderiv ℝ hm y‖ ^ 2 ≤ ∫ x, g x :=
    (setIntegral_mono_on hfi hgi.integrableOn hS hfg).trans
      (setIntegral_le_integral hgi (Eventually.of_forall fun x => by positivity))
  have hs1 : s ≤ 1 := by linarith [div_pos hη hr]
  obtain ⟨z, hz⟩ := smooth_ipi hn hopen hbdd hconv hr hball hD hP0 hP (σ := s) hs0 hs1 hm
    (hhd.of_le (by norm_num))
  refine ⟨z, hz.trans ?_⟩
  have hC : 0 ≤ (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) := by positivity
  apply mul_le_mul_of_nonneg_left _ hC
  calc _ ≤ ∫ x, g x := hL
    _ ≤ _ := hibp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hR


def N (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := (eLpNorm f 2 volume).toReal

lemma N_sq {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 volume) : N f ^ 2 = ∫ x, f x ^ 2 := by
  rw [N, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h2 : (2:ENNReal).toReal = 2 := by norm_num
  simp only [h2]
  have hX : 0 ≤ ∫ x, ‖f x‖ ^ (2:ℝ) := integral_nonneg (fun x => by positivity)
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hX]
  norm_num

lemma N_nn (f : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ N f := ENNReal.toReal_nonneg

lemma N_add_le {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    N (f + g) ≤ N f + N g :=
  ENNReal.toReal_le_add (eLpNorm_add_le hf.1 hg.1 one_le_two) hf.eLpNorm_ne_top hg.eLpNorm_ne_top

lemma N_mono {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 volume) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    N f ≤ N g :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono h)

lemma N_sub_comm (f g : EuclideanSpace ℝ (Fin n) → ℝ) : N (f - g) = N (g - f) := by
  rw [N, N, eLpNorm_sub_comm]

lemma N_abs_sub {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |N f - N g| ≤ N (f - g) := by
  have h1 := N_add_le (hf.sub hg) hg
  have h2 := N_add_le (hg.sub hf) hf
  simp only [sub_add_cancel] at h1 h2
  rw [N_sub_comm g f] at h2
  rw [abs_le]; constructor <;> linarith

lemma N_smul_ind {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (z : ℝ) :
    N (S.indicator fun _ => z) = |z| * (volume S).toReal ^ (1 / 2 : ℝ) := by
  rw [N, eLpNorm_indicator_const hS two_ne_zero ENNReal.ofNat_ne_top]
  simp [ENNReal.toReal_mul, ENNReal.toReal_rpow]

lemma moll_memLp (hopen : IsOpen K) (hbdd : Bornology.IsBounded K) (ψ : ContDiffBump (0 : Space n))
    (f : L2 K) : MemLp (moll ψ (K.indicator fun y => f y)) 2 volume :=
  (moll_cont hopen ψ f).memLp_of_hasCompactSupport (moll_hcs ψ (ind_hcs hbdd f))

lemma N_ind (hopen : IsOpen K) (f : L2 K) : N (K.indicator fun y => f y) = ‖f‖ := by
  rw [N, eLpNorm_indicator_eq_eLpNorm_restrict hopen.measurableSet, Lp.norm_def]

lemma conv_N (hopen : IsOpen K) (f : L2 K) (φ : ℕ → ContDiffBump (0 : Space n))
    (hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => N ((K.indicator fun y => f y) - moll (φ m) (K.indicator fun y => f y)))
      atTop (𝓝 0) := by
  have := MeasureTheory.tendsto_eLpNorm_sub_normed_convolution (p := 2) one_le_two
    ENNReal.ofNat_ne_top φ hφ _ (ind_memLp hopen f)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  exact h2

lemma conv_sq (hopen : IsOpen K) (hbdd : Bornology.IsBounded K) (f : L2 K)
    (φ : ℕ → ContDiffBump (0 : Space n)) (hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, (moll (φ m) (K.indicator fun y => f y) x) ^ 2) atTop (𝓝 (‖f‖ ^ 2)) := by
  have e : ∀ m, ∫ x, (moll (φ m) (K.indicator fun y => f y) x) ^ 2 =
      N (moll (φ m) (K.indicator fun y => f y)) ^ 2 := fun m => (N_sq (moll_memLp hopen hbdd _ f)).symm
  simp_rw [e]
  refine Tendsto.pow ?_ 2
  rw [← N_ind hopen f]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) (conv_N hopen f φ hφ)
  rw [Real.norm_eq_abs, N_sub_comm]
  exact N_abs_sub (moll_memLp hopen hbdd _ f) (ind_memLp hopen f) |>.trans_eq (by rw [N_sub_comm])

lemma Fm_integral (hopen : IsOpen K) (hbdd : Bornology.IsBounded K) (ψ : ContDiffBump (0 : Space n))
    (G : Fin n → Fin n → L2 K) :
    ∫ x, Fm ψ G x = ∑ i, ∑ j, if i < j then ∫ x, (moll ψ (K.indicator fun y => G i j y) x) ^ 2
      else 0 := by
  have hI : ∀ i j, Integrable (fun x => if i < j then (moll ψ (K.indicator fun y => G i j y) x) ^ 2
      else 0) := by
    intro i j
    split_ifs
    · exact (moll_memLp hopen hbdd ψ (G i j)).integrable_sq
    · exact integrable_zero _ _ _
  unfold Fm
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hI i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finset_sum _ (fun j _ => hI i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

lemma conv_F (hopen : IsOpen K) (hbdd : Bornology.IsBounded K) (G : Fin n → Fin n → L2 K)
    (φ : ℕ → ContDiffBump (0 : Space n)) (hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, Fm (φ m) G x) atTop (𝓝 (antiEnergy G)) := by
  simp_rw [Fm_integral hopen hbdd]
  unfold antiEnergy
  refine tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ => ?_))
  split_ifs
  · exact conv_sq hopen hbdd (G i j) φ hφ
  · exact tendsto_const_nhds


lemma sq_ind {S : Set (Space n)} (g : Space n → ℝ) :
    (fun x => (S.indicator g x) ^ 2) = S.indicator (fun x => g x ^ 2) := by
  funext x; by_cases hx : x ∈ S <;> simp [hx]

lemma lim_eps (hn : 1 ≤ n) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P)
    (h : L2 K) (G : Fin n → Fin n → L2 K) (hG : ∀ i j, G i j = -G j i)
    (heq : GradEqDiv h G) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {τ : ℝ} (hτ : 0 < τ) :
    ∃ z : ℝ, N ({y | gaugeAt K c y < s}.indicator (fun y => h y - z)) ≤
      Real.sqrt ((128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) * (4 * (1 / r) ^ 2 * antiEnergy G)) + τ := by
  set C := (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) with hC
  set η := (1 - s) * r / 4 with hηdef
  have hη : 0 < η := by rw [hηdef]; have : 0 < 1 - s := by linarith
                        positivity
  have hs' : 0 < 1 - s := by linarith
  let φ : ℕ → ContDiffBump (0 : Space n) := fun m =>
    bump ((1 - s) * r / 2 * (1 / ((m : ℝ) + 1))) (by positivity)
  have hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((1 - s) * r / 2)
    simpa [φ, bump_rOut] using this
  set Hf := K.indicator fun y => h y with hHf
  have hA : Tendsto (fun m => Real.sqrt (C * (4 * (1 / r) ^ 2 * ∫ x, Fm (φ m) G x)) +
      N (Hf - moll (φ m) Hf)) atTop
      (𝓝 (Real.sqrt (C * (4 * (1 / r) ^ 2 * antiEnergy G)) + 0)) :=
    ((((conv_F hopen hbdd G φ hφ).const_mul _).const_mul _).sqrt).add (conv_N hopen h φ hφ)
  have hev := hA.eventually (gt_mem_nhds (by linarith :
    Real.sqrt (C * (4 * (1 / r) ^ 2 * antiEnergy G)) + 0 <
      Real.sqrt (C * (4 * (1 / r) ^ 2 * antiEnergy G)) + τ))
  obtain ⟨m, hm⟩ := hev.exists
  have hsum : s + 2 * (η / r) + (φ m).rOut / r ≤ 1 := by
    simp only [φ, bump_rOut, hηdef]
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have h2 : (1 - s) * r / 2 * (1 / ((m : ℝ) + 1)) ≤ (1 - s) * r / 2 :=
      mul_le_of_le_one_right (by positivity) h1
    have h3 : (1 - s) * r / 2 * (1 / ((m : ℝ) + 1)) / r ≤ (1 - s) / 2 := by
      rw [div_le_iff₀ hr]; nlinarith
    have h4 : (1 - s) * r / 4 / r = (1 - s) / 4 := by field_simp
    rw [h4]; linarith
  obtain ⟨z, hz⟩ := step_eps hn hopen hbdd hconv hr hball hD hP0 hP h G hG heq hs0 hη (φ m) hsum
  refine ⟨z, ?_⟩
  set S := {y | gaugeAt K c y < s} with hSdef
  have hS : MeasurableSet S :=
    (isOpen_lt (g_cont hconv hr hball) continuous_const).measurableSet
  have hSK : S ⊆ K := fun y hy => (g_mem hopen hconv hr hball y).2 (lt_trans hy hs1)
  have hSf : volume S ≠ ⊤ := ((hbdd.subset hSK).measure_lt_top).ne
  set mh := moll (φ m) Hf with hmh
  have e : S.indicator (fun y => h y - z) =
      S.indicator (Hf - mh) + (S.indicator mh - S.indicator (fun _ => z)) := by
    funext y
    by_cases hy : y ∈ S
    · simp [Set.indicator_of_mem hy, hHf, hSK hy]
    · simp [hy]
  have hmhL : MemLp mh 2 volume := moll_memLp hopen hbdd _ h
  have hdiff : MemLp (Hf - mh) 2 volume := (ind_memLp hopen h).sub hmhL
  have h2L : MemLp (S.indicator mh - S.indicator (fun _ => z)) 2 volume :=
    (hmhL.indicator hS).sub (memLp_indicator_const 2 hS z (Or.inr hSf))
  have e2 : S.indicator mh - S.indicator (fun _ => z) = S.indicator (fun y => mh y - z) := by
    funext y; by_cases hy : y ∈ S <;> simp [hy]
  have hb2 : N (S.indicator mh - S.indicator (fun _ => z)) ≤
      Real.sqrt (C * (4 * (1 / r) ^ 2 * ∫ x, Fm (φ m) G x)) := by
    rw [← abs_of_nonneg (N_nn _)]
    apply Real.abs_le_sqrt
    rw [N_sq h2L, e2, sq_ind, integral_indicator hS]
    exact hz
  have hb1 : N (S.indicator (Hf - mh)) ≤ N (Hf - mh) :=
    N_mono hdiff (fun y => norm_indicator_le_norm_self _ _)
  rw [e]
  have := N_add_le (hdiff.indicator hS) h2L
  linarith


lemma N_sub_le {f g : Space n → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    N (f - g) ≤ N f + N g := by
  have := N_add_le hf hg.neg
  rw [← sub_eq_add_neg] at this
  have e : N (-g) = N g := by rw [N, N, eLpNorm_neg]
  linarith

lemma N_const_ind {S : Set (Space n)} (hS : MeasurableSet S) (z : ℝ) :
    N (S.indicator fun _ => z) = |z| * Real.sqrt (volume S).toReal := by
  rw [N_smul_ind hS, Real.sqrt_eq_rpow]

lemma final (hn : 1 ≤ n) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P)
    (h : L2 K) (hh : centered h) (G : Fin n → Fin n → L2 K) (hG : ∀ i j, G i j = -G j i)
    (heq : GradEqDiv h G) :
    ‖h‖ ^ 2 ≤ 4 * (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2 * antiEnergy G := by
  set C := (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) with hCdef
  have hC : 0 ≤ C := by positivity
  have hAE : 0 ≤ antiEnergy G := by
    unfold antiEnergy
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
    split_ifs <;> positivity
  set A := Real.sqrt (C * (4 * (1 / r) ^ 2 * antiEnergy G)) with hAdef
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = 4 * C / r ^ 2 * antiEnergy G := by
    rw [hAdef, Real.sq_sqrt (by positivity)]; field_simp
  have hK : MeasurableSet K := hopen.measurableSet
  haveI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  set Hf := K.indicator fun y => h y with hHfdef
  have hHf : MemLp Hf 2 volume := ind_memLp hopen h
  have hfin : ∀ T ⊆ K, volume T ≠ ⊤ := fun T hT => (hbdd.subset hT).measure_lt_top.ne
  have hdec : ∀ T ⊆ K, ∀ z : ℝ,
      T.indicator (fun y => h y - z) = T.indicator Hf - T.indicator (fun _ => z) := by
    intro T hT z; funext y
    by_cases hy : y ∈ T
    · simp [hy, hHfdef, hT hy]
    · simp [hy]
  have hcL : ∀ T ⊆ K, MeasurableSet T → ∀ z : ℝ, MemLp (T.indicator (fun _ => z)) 2 volume :=
    fun T hT hTm z => memLp_indicator_const 2 hTm z (Or.inr (hfin T hT))
  have hTL : ∀ T ⊆ K, MeasurableSet T → ∀ z : ℝ,
      MemLp (T.indicator (fun y => h y - z)) 2 volume := by
    intro T hT hTm z; rw [hdec T hT z]; exact (hHf.indicator hTm).sub (hcL T hT hTm z)
  -- centering
  have hcent : ∀ z : ℝ, N Hf ≤ N (K.indicator (fun y => h y - z)) := by
    intro z
    have hL2 := Lp.memLp h
    have hi1 : Integrable (fun y => h y) (volume.restrict K) := hL2.integrable one_le_two
    have hi2 : Integrable (fun y => h y ^ 2) (volume.restrict K) := hL2.integrable_sq
    have e1 : N Hf ^ 2 = ∫ y in K, h y ^ 2 := by
      rw [N_sq hHf, hHfdef, sq_ind, integral_indicator hK]
    have e2 : N (K.indicator (fun y => h y - z)) ^ 2 = ∫ y in K, (h y - z) ^ 2 := by
      rw [N_sq (hTL K le_rfl hK z), sq_ind, integral_indicator hK]
    have e3 : ∫ y in K, (h y - z) ^ 2 =
        (∫ y in K, h y ^ 2) - 2 * z * (∫ y in K, h y) + z ^ 2 * (volume K).toReal := by
      have : (fun y => (h y - z) ^ 2) = fun y => h y ^ 2 - 2 * z * h y + z ^ 2 := by
        funext y; ring
      rw [this]
      have i1 : ∫ y in K, (h y ^ 2 - 2 * z * h y + z ^ 2) =
          (∫ y in K, (h y ^ 2 - 2 * z * h y)) + ∫ _ in K, z ^ 2 :=
        integral_add (hi2.sub (hi1.const_mul _)) (integrable_const _)
      have i2 : ∫ y in K, (h y ^ 2 - 2 * z * h y) = (∫ y in K, h y ^ 2) - ∫ y in K, 2 * z * h y :=
        integral_sub hi2 (hi1.const_mul _)
      have i3 : ∫ y in K, 2 * z * h y = 2 * z * ∫ y in K, h y := integral_const_mul _ _
      have i4 : ∫ _ in K, z ^ 2 = (volume K).toReal * z ^ 2 := by
        simp [integral_const, Measure.real, smul_eq_mul]
      rw [i1, i2, i3, i4]; ring
    have hc : ∫ y in K, h y = 0 := hh
    rw [hc] at e3
    have : N Hf ^ 2 ≤ N (K.indicator (fun y => h y - z)) ^ 2 := by
      rw [e1, e2, e3]; nlinarith [ENNReal.toReal_nonneg (a := volume K)]
    exact (pow_le_pow_iff_left₀ (N_nn _) (N_nn _) two_ne_zero).1 this
  suffices hmain : ‖h‖ ≤ A by
    rw [hCdef] at hA2 ⊢
    calc ‖h‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmain 2
      _ = _ := hA2
  rw [← N_ind hopen h]
  apply le_of_forall_pos_le_add
  intro ε hε
  set τ := ε / 3 with hτdef
  have hτ : 0 < τ := by positivity
  set p := gaugeAt K c with hp
  have hpc : Continuous p := g_cont hconv hr hball
  have hSm : ∀ s : ℝ, MeasurableSet {y | p y < s} :=
    fun s => (isOpen_lt hpc continuous_const).measurableSet
  have hSK : ∀ s : ℝ, s ≤ 1 → {y | p y < s} ⊆ K :=
    fun s hs y hy => (g_mem hopen hconv hr hball y).2 (lt_of_lt_of_le hy hs)
  -- lower volume bound
  set β := Real.sqrt (volume (Metric.ball c (r / 2))).toReal with hβdef
  have hβ : 0 < β := by
    apply Real.sqrt_pos.2
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by positivity)).ne'
      measure_ball_lt_top.ne
  have hβle : ∀ s : ℝ, 1 / 2 ≤ s → s ≤ 1 → β ≤ Real.sqrt (volume {y | p y < s}).toReal := by
    intro s hs hs1
    apply Real.sqrt_le_sqrt
    apply ENNReal.toReal_mono (hfin _ (hSK s hs1))
    apply measure_mono
    intro y hy
    simp only [Set.mem_setOf_eq]
    have := g_le hr hball y
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have : ‖y - c‖ / r < 1 / 2 := by rw [div_lt_iff₀ hr]; linarith
    linarith
  obtain ⟨δ, hδ, hδL⟩ := hHf.eLpNorm_indicator_le one_le_two ENNReal.ofNat_ne_top hτ
  set Z := (A + τ + N Hf) / β with hZdef
  have hZ0 : 0 ≤ Z := by have := N_nn Hf; positivity
  set δ2 := (τ / (Z + 1)) ^ 2 with hδ2def
  have hδ2 : 0 < δ2 := by positivity
  let sk : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hsk_lt : ∀ k, sk k < 1 := fun k => by
    simp only [sk]; have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hsk_half : ∀ k, 1 / 2 ≤ sk k := fun k => by
    simp only [sk]
    have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
      gcongr; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have hsk_mono : Monotone sk := fun a b hab => by
    simp only [sk]
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) := by gcongr
    linarith
  let T : ℕ → Set (Space n) := fun k => K \ {y | p y < sk k}
  have hTanti : Antitone T := fun a b hab =>
    Set.diff_subset_diff_right (fun y hy => lt_of_lt_of_le hy (hsk_mono hab))
  have hTinter : ⋂ k, T k = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hy : y ∈ K
    · have h1 := (g_mem hopen hconv hr hball y).1 hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < 1 - p y)
      refine ⟨k, fun hT => hT.2 ?_⟩
      simp only [Set.mem_setOf_eq, sk]
      have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by gcongr; linarith
      linarith
    · exact ⟨0, fun hT => hy hT.1⟩
  have hTlim := tendsto_measure_iInter_atTop (μ := volume)
    (fun k => (hK.diff (hSm (sk k))).nullMeasurableSet) hTanti ⟨0, hfin _ Set.diff_subset⟩
  rw [hTinter, measure_empty] at hTlim
  have hpos : (0 : ENNReal) < ENNReal.ofReal (min δ δ2) := ENNReal.ofReal_pos.2 (lt_min hδ hδ2)
  obtain ⟨k, hk⟩ := (hTlim.eventually (gt_mem_nhds hpos)).exists
  simp only [Function.comp] at hk
  set s := sk k with hsdef
  set S := {y | p y < s} with hSdef
  obtain ⟨z, hz⟩ := lim_eps hn hopen hbdd hconv hr hball hD hP0 hP h G hG heq (s := s)
    (by linarith [hsk_half k]) (hsk_lt k) hτ
  have hSK' : S ⊆ K := hSK s (hsk_lt k).le
  have hTK : T k ⊆ K := Set.diff_subset
  have hTm : MeasurableSet (T k) := hK.diff (hSm s)
  have hzb : |z| ≤ Z := by
    have e : S.indicator (fun _ => z) = S.indicator Hf - S.indicator (fun y => h y - z) := by
      rw [hdec S hSK' z, sub_sub_cancel]
    have h1 := N_sub_le (hHf.indicator (hSm s)) (hTL S hSK' (hSm s) z)
    rw [← e, N_const_ind (hSm s)] at h1
    have h2 : N (S.indicator Hf) ≤ N Hf := N_mono hHf (fun y => norm_indicator_le_norm_self _ _)
    have h3 := hβle s (hsk_half k) (hsk_lt k).le
    rw [hZdef, le_div_iff₀ hβ]
    calc |z| * β ≤ |z| * Real.sqrt (volume S).toReal := mul_le_mul_of_nonneg_left h3 (abs_nonneg z)
      _ ≤ _ := by linarith
  have hvT : (volume (T k)).toReal ≤ δ2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk.le
    rw [ENNReal.toReal_ofReal (le_min hδ.le hδ2.le)] at h1
    exact h1.trans (min_le_right _ _)
  have htail : N ((T k).indicator (fun y => h y - z)) ≤ τ + τ := by
    rw [hdec (T k) hTK z]
    refine (N_sub_le (hHf.indicator hTm) (hcL _ hTK hTm z)).trans (add_le_add ?_ ?_)
    · have := hδL (T k) hTm (hk.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
      exact ENNReal.toReal_le_of_le_ofReal hτ.le this
    · rw [N_const_ind hTm]
      have hs : Real.sqrt (volume (T k)).toReal ≤ τ / (Z + 1) := by
        calc _ ≤ Real.sqrt δ2 := Real.sqrt_le_sqrt hvT
          _ = τ / (Z + 1) := Real.sqrt_sq (by positivity)
      calc |z| * Real.sqrt (volume (T k)).toReal ≤ Z * (τ / (Z + 1)) :=
            mul_le_mul hzb hs (Real.sqrt_nonneg _) hZ0
        _ ≤ τ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hsplit : K.indicator (fun y => h y - z) =
      S.indicator (fun y => h y - z) + (T k).indicator (fun y => h y - z) := by
    funext y
    by_cases hyS : y ∈ S
    · have hyT : y ∉ T k := fun hT => hT.2 hyS
      simp [hyS, hyT, hSK' hyS]
    · by_cases hyK : y ∈ K
      · have hyT : y ∈ T k := ⟨hyK, hyS⟩
        simp [hyS, hyT, hyK]
      · have hyT : y ∉ T k := fun hT => hyK hT.1
        simp [hyS, hyT, hyK]
  have h4 := N_add_le (hTL S hSK' (hSm s) z) (hTL (T k) hTK hTm z)
  rw [← hsplit] at h4
  have h5 := hcent z
  linarith

end KVAux_residual

open HitRunGaps.Spectral HitRunGaps.Spectral.KV in
theorem solution {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P)
    (h : L2 K) (hh : centered h) (G : Fin n → Fin n → L2 K) (hG : ∀ i j, G i j = -G j i)
    (heq : GradEqDiv h G) :
    ‖h‖ ^ 2 ≤ 4 * (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2 * antiEnergy G :=
  KVAux_residual.final hn hopen hbdd hconv hr hball hD hP0 hP h hh G hG heq
