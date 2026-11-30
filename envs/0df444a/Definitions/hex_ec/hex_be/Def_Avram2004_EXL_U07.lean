-- Prove2me | Definitions.hex_ec.hex_be.Def_Avram2004_EXL_U07
-- name    : Avram2004_EXL_U07
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:31:22.288699+00:00
-- url     : https://prove2.me/theorems/ecbec1cb-aa1a-5ad2-8d6b-11661ea774cb
-- title:
--   Spectrally negative Lévy library, unit 07
-- statement:
--   Unit 07 of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_bc.hex_4b.Def_Avram2004_EXL_U06
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Avram2004.Canadized.PathCR

lemma cadlag_bdd (f : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt f (Set.Ici s) s)
    (hl : ∀ s : ℝ≥0, 0 < s → ∃ l, Tendsto f (𝓝[<] s) (𝓝 l)) {K : Set ℝ≥0} (hK : IsCompact K) :
    ∃ B, ∀ u ∈ K, |f u| ≤ B := by
  refine hK.induction_on (p := fun S => ∃ B, ∀ u ∈ S, |f u| ≤ B) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨B, hB⟩
    exact ⟨B, fun u hu => hB u (hST hu)⟩
  · rintro S T ⟨B, hB⟩ ⟨C, hC⟩
    exact ⟨max B C, fun u hu => hu.elim (fun h => (hB u h).trans (le_max_left _ _))
      (fun h => (hC u h).trans (le_max_right _ _))⟩
  · intro x _
    have h1 : ∀ᶠ u in 𝓝[≥] x, |f u| ≤ |f x| + 1 :=
      (Filter.Tendsto.abs (hr x)).eventually_le_const (lt_add_one _)
    have h2 : ∃ C, ∀ᶠ u in 𝓝[<] x, |f u| ≤ C := by
      rcases (show (0 : ℝ≥0) ≤ x from zero_le).eq_or_lt with hx | hx
      · refine ⟨0, ?_⟩
        rw [← hx]
        have : Set.Iio (0 : ℝ≥0) = ∅ := by ext u; simp
        rw [this, nhdsWithin_empty]
        exact Filter.eventually_bot
      · obtain ⟨l, hl⟩ := hl x hx
        exact ⟨|l| + 1, (Filter.Tendsto.abs hl).eventually_le_const (lt_add_one _)⟩
    obtain ⟨C, hC⟩ := h2
    have h3 : ∀ᶠ u in 𝓝 x, |f u| ≤ max C (|f x| + 1) := by
      rw [← nhdsLT_sup_nhdsGE]
      exact Filter.eventually_sup.2 ⟨hC.mono fun u hu => hu.trans (le_max_left _ _),
        h1.mono fun u hu => hu.trans (le_max_right _ _)⟩
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h3, ⟨_, fun u hu => hu⟩⟩

lemma cadlag_bddAbove (f : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt f (Set.Ici s) s)
    (hl : ∀ s : ℝ≥0, 0 < s → ∃ l, Tendsto f (𝓝[<] s) (𝓝 l)) (t : ℝ≥0) :
    BddAbove (f '' Set.Icc 0 t) := by
  obtain ⟨B, hB⟩ := cadlag_bdd f hr hl (isCompact_Icc (a := (0 : ℝ≥0)) (b := t))
  refine ⟨B, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (le_abs_self _).trans (hB u hu)

lemma supIcc_nonempty (f : ℝ≥0 → ℝ) (t : ℝ≥0) : (f '' Set.Icc 0 t).Nonempty :=
  ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩

lemma le_supIcc (f : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt f (Set.Ici s) s)
    (hl : ∀ s : ℝ≥0, 0 < s → ∃ l, Tendsto f (𝓝[<] s) (𝓝 l)) {u t : ℝ≥0} (hut : u ≤ t) :
    f u ≤ sSup (f '' Set.Icc 0 t) :=
  le_csSup (cadlag_bddAbove f hr hl t) ⟨u, ⟨zero_le, hut⟩, rfl⟩

lemma supIcc_mono (f : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt f (Set.Ici s) s)
    (hl : ∀ s : ℝ≥0, 0 < s → ∃ l, Tendsto f (𝓝[<] s) (𝓝 l)) :
    Monotone (fun t => sSup (f '' Set.Icc 0 t)) := by
  intro s t hst
  exact csSup_le_csSup (cadlag_bddAbove f hr hl t) (supIcc_nonempty f s)
    (Set.image_mono (Set.Icc_subset_Icc le_rfl hst))

lemma supIcc_rightCont (f : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt f (Set.Ici s) s)
    (hl : ∀ s : ℝ≥0, 0 < s → ∃ l, Tendsto f (𝓝[<] s) (𝓝 l)) (t : ℝ≥0) :
    ContinuousWithinAt (fun t => sSup (f '' Set.Icc 0 t)) (Set.Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hr t) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {u} hu hdist => ?_⟩
  have hu' : t ≤ u := hu
  have hmono : sSup (f '' Set.Icc 0 t) ≤ sSup (f '' Set.Icc 0 u) := supIcc_mono f hr hl hu'
  have hup : sSup (f '' Set.Icc 0 u) ≤ sSup (f '' Set.Icc 0 t) + ε / 2 := by
    apply csSup_le (supIcc_nonempty f u)
    rintro _ ⟨v, hv, rfl⟩
    by_cases hvt : v ≤ t
    · have := le_supIcc f hr hl hvt
      linarith
    · replace hvt := not_le.mp hvt
      have hd : dist v t < δ := by
        rw [NNReal.dist_eq] at hdist ⊢
        have h1 : ((t : ℝ)) ≤ v := by exact_mod_cast hvt.le
        have h2 : ((v : ℝ)) ≤ u := by exact_mod_cast hv.2
        rw [abs_of_nonneg (by linarith)]
        rw [abs_of_nonneg (by linarith)] at hdist
        linarith
      have := hδ' (show v ∈ Set.Ici t from hvt.le) hd
      rw [Real.dist_eq, abs_lt] at this
      have := le_supIcc f hr hl (le_refl t)
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma measurable_of_rightCont (F : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt F (Set.Ici s) s) :
    Measurable (fun u : ℝ => F u.toNNReal) := by
  let c : ℕ → ℕ → ℝ≥0 := fun n k => (k : ℝ≥0) / 2 ^ n
  let G : ℕ → ℝ → ℝ := fun n u => F (c n ⌈u.toNNReal * 2 ^ n⌉₊)
  have hG : ∀ n, Measurable (G n) := by
    intro n
    have h1 : Measurable (fun u : ℝ => ⌈u.toNNReal * 2 ^ n⌉₊) :=
      ((measurable_real_toNNReal).mul_const _).nat_ceil
    exact (measurable_from_nat (f := fun k => F (c n k))).comp h1
  refine measurable_of_tendsto_metrizable hG ?_
  rw [tendsto_pi_nhds]
  intro u
  set v := u.toNNReal
  have hlim : Tendsto (fun n => c n ⌈v * 2 ^ n⌉₊) atTop (𝓝[≥] v) := by
    have hge : ∀ n, v ≤ c n ⌈v * 2 ^ n⌉₊ := by
      intro n
      simp only [c]
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hle : ∀ n, c n ⌈v * 2 ^ n⌉₊ ≤ v + 1 / 2 ^ n := by
      intro n
      simp only [c]
      rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall hge⟩
    have h0 : Tendsto (fun n : ℕ => v + 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 (v + 0)) := by
      refine tendsto_const_nhds.add ?_
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hge hle
  exact (hr v).tendsto.comp hlim

end Avram2004.Canadized.PathCR
namespace Avram2004.Canadized.AV2

lemma path_rc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (x : ℝ) (ω : Ω) :
    ∀ s, ContinuousWithinAt (fun u => x + X u ω) (Set.Ici s) s :=
  fun s => continuousWithinAt_const.add (hX.right_continuous ω s)

lemma path_ll {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (x : ℝ) (ω : Ω) :
    ∀ s : ℝ≥0, 0 < s → ∃ l, Tendsto (fun u => x + X u ω) (𝓝[<] s) (𝓝 l) := by
  intro s hs
  obtain ⟨l, hl⟩ := hX.left_limits ω s hs
  exact ⟨x + l, tendsto_const_nhds.add hl⟩

lemma refl_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s0 x : ℝ) (ω : Ω) (t : ℝ≥0) : 0 ≤ Shared.refl s0 x X t ω := by
  unfold Shared.refl Shared.runMax
  have h1 := PathCR.le_supIcc _ (path_rc hX x ω) (path_ll hX x ω) (le_refl t)
  have h2 := le_max_right s0 (sSup ((fun u => x + X u ω) '' Set.Icc 0 t))
  linarith

lemma refl_rc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s0 x : ℝ) (ω : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun t => Shared.refl s0 x X t ω) (Set.Ici t) t := by
  unfold Shared.refl Shared.runMax
  exact (continuousWithinAt_const.max
    (PathCR.supIcc_rightCont _ (path_rc hX x ω) (path_ll hX x ω) t)).sub (path_rc hX x ω t)

lemma refl_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s0 x : ℝ) (ω : Ω) (T : ℝ≥0) :
    ∃ B, ∀ t ∈ Set.Icc 0 T, Shared.refl s0 x X t ω ≤ B := by
  obtain ⟨B, hB⟩ := PathCR.cadlag_bdd _ (path_rc hX x ω) (path_ll hX x ω)
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T))
  refine ⟨max s0 B + B, fun t ht => ?_⟩
  unfold Shared.refl Shared.runMax
  have h1 : sSup ((fun u => x + X u ω) '' Set.Icc 0 t) ≤ B := by
    apply csSup_le (PathCR.supIcc_nonempty _ t)
    rintro _ ⟨u, hu, rfl⟩
    exact (le_abs_self _).trans (hB u ⟨hu.1, hu.2.trans ht.2⟩)
  have h2 := hB t ht
  have h3 : -(x + X t ω) ≤ B := (neg_le_abs _).trans h2
  have h4 := max_le_max_left s0 h1
  linarith

lemma integrand_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s0 x : ℝ) (ω : Ω) (a : ℝ) :
    Measurable (fun u : ℝ => Real.exp (-a * u + Shared.refl s0 x X u.toNNReal ω)) := by
  have hm := PathCR.measurable_of_rightCont _ (refl_rc hX s0 x ω)
  exact Real.measurable_exp.comp ((measurable_const.mul measurable_id).add hm)

lemma integrand_intOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s0 x : ℝ) (ω : Ω) (a T : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-a * u + Shared.refl s0 x X u.toNNReal ω))
      (Set.Ioc 0 T) := by
  obtain ⟨B, hB⟩ := refl_bdd hX s0 x ω T.toNNReal
  refine Measure.integrableOn_of_bounded (M := Real.exp (|a| * |T| + B)) (by simp)
    (integrand_meas hX s0 x ω a).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have h1 : -a * u ≤ |a| * |T| := by
    have : |(-a) * u| ≤ |a| * |T| := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (by rw [abs_of_pos hu.1, abs_of_pos (hu.1.trans_le hu.2)]; exact hu.2)
        (abs_nonneg a)
    exact (le_abs_self _).trans this
  have h2 : Shared.refl s0 x X u.toNNReal ω ≤ B :=
    hB _ ⟨zero_le, Real.toNNReal_le_toNNReal hu.2⟩
  linarith

lemma runIntegral_some {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s0 x : ℝ) (ω : Ω) (a : ℝ) (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (hT : τ ω = (T : WithTop ℝ≥0)) :
    runIntegral a (Shared.refl s0 x X) τ ω =
      ENNReal.ofReal (∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-a * u + Shared.refl s0 x X u.toNNReal ω)) := by
  unfold runIntegral
  have hset : {t : ℝ | 0 < t ∧ ((t.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω} = Set.Ioc 0 (T : ℝ) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Ioc, hT, WithTop.coe_le_coe]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, Real.toNNReal_le_iff_le_coe.1 h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, Real.toNNReal_le_iff_le_coe.2 h1⟩
  rw [hset, intervalIntegral.integral_of_le T.coe_nonneg, ofReal_integral_eq_lintegral_ofReal]
  · exact integrand_intOn hX s0 x ω a T
  · exact Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)

lemma payoffAt_some {Ω : Type*} (a : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (T : ℝ≥0) (hT : τ ω = (T : WithTop ℝ≥0)) :
    payoffAt a Y τ ω = ENNReal.ofReal (Real.exp (-a * (T : ℝ) + Y T ω)) := by
  unfold payoffAt
  rw [hT]

lemma U_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (α lam p : ℝ) (hlam : 0 ≤ lam)
    (hge : ∀ y : ℝ, 0 ≤ y → Real.exp y ≤ hCR P X p lam y) (s0 x : ℝ) (ω : Ω) (T σ : ℝ≥0)
    (hTσ : T ≤ σ) :
    ENNReal.ofReal (Real.exp (-(α + lam) * (σ : ℝ) + Shared.refl s0 x X σ ω)) +
      ENNReal.ofReal lam * ENNReal.ofReal (∫ u in (0 : ℝ)..(T : ℝ),
        Real.exp (-(α + lam) * u + Shared.refl s0 x X u.toNNReal ω)) ≤
      ENNReal.ofReal (U P X α lam p s0 x σ ω) := by
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-(α + lam) * u + Shared.refl s0 x X u.toNNReal ω) :=
    intervalIntegral.integral_nonneg T.coe_nonneg (fun _ _ => (Real.exp_pos _).le)
  rw [← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg hlam hI0)]
  apply ENNReal.ofReal_le_ofReal
  unfold U
  have h1 : Real.exp (-(α + lam) * (σ : ℝ) + Shared.refl s0 x X σ ω) ≤
      Real.exp (-(α + lam) * (σ : ℝ)) * hCR P X p lam (Shared.refl s0 x X σ ω) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hge _ (refl_nonneg hX s0 x ω σ)) (Real.exp_pos _).le
  have h2 : ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-(α + lam) * u + Shared.refl s0 x X u.toNNReal ω) ≤
      ∫ u in (0 : ℝ)..(σ : ℝ), Real.exp (-(α + lam) * u + Shared.refl s0 x X u.toNNReal ω) := by
    apply intervalIntegral.integral_mono_interval le_rfl T.coe_nonneg (by exact_mod_cast hTσ)
    · exact Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le σ.coe_nonneg).2
        (integrand_intOn hX s0 x ω _ σ)
  have h3 := mul_le_mul_of_nonneg_left h2 hlam
  linarith

lemma U_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (α lam p : ℝ) (hlam : 0 ≤ lam)
    (hge : ∀ y : ℝ, 0 ≤ y → Real.exp y ≤ hCR P X p lam y) (s0 x : ℝ) (ω : Ω) (σ : ℝ≥0) :
    0 ≤ U P X α lam p s0 x σ ω := by
  unfold U
  have h1 : 0 ≤ hCR P X p lam (Shared.refl s0 x X σ ω) :=
    (Real.exp_pos _).le.trans (hge _ (refl_nonneg hX s0 x ω σ))
  have h2 : 0 ≤ ∫ u in (0 : ℝ)..(σ : ℝ), Real.exp (-(α + lam) * u + Shared.refl s0 x X u.toNNReal ω) :=
    intervalIntegral.integral_nonneg σ.coe_nonneg (fun _ _ => (Real.exp_pos _).le)
  have := mul_nonneg (Real.exp_pos (-(α + lam) * (σ : ℝ))).le h1
  have := mul_nonneg hlam h2
  linarith

lemma U_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (α lam p z : ℝ) (hz : 0 ≤ z) (ω : Ω) :
    U P X α lam p 0 (-z) 0 ω = hCR P X p lam z := by
  unfold U
  have h0 := hX.start_zero ω
  have : Shared.refl 0 (-z) X 0 ω = z := by
    unfold Shared.refl Shared.runMax
    have : (fun u => -z + X u ω) '' Set.Icc (0 : ℝ≥0) 0 = {-z} := by
      rw [Set.Icc_self, Set.image_singleton, h0, add_zero]
    rw [this, csSup_singleton, h0, max_eq_left (by linarith)]
    ring
  rw [this]
  simp

noncomputable def grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

lemma grid_mono (n : ℕ) : Monotone (grid n) := by
  intro i j hij
  unfold grid
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

lemma grid_ceil_ge (n : ℕ) (v : ℝ≥0) : v ≤ grid n ⌈v * 2 ^ n⌉₊ := by
  unfold grid
  rw [le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma grid_tendsto (v : ℝ≥0) : Tendsto (fun n => grid n ⌈v * 2 ^ n⌉₊) atTop (𝓝[≥] v) := by
  have hle : ∀ n, grid n ⌈v * 2 ^ n⌉₊ ≤ v + 1 / 2 ^ n := by
    intro n
    unfold grid
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall (grid_ceil_ge · v)⟩
  have h0 : Tendsto (fun n : ℕ => v + 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 (v + 0)) := by
    refine tendsto_const_nhds.add ?_
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (grid_ceil_ge · v) hle

noncomputable def gridFilt {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (n : ℕ) :
    Filtration ℕ m where
  seq k := 𝓕 (grid n k)
  mono' _ _ hij := 𝓕.mono (grid_mono n hij)
  le' _ := 𝓕.le _

noncomputable def gridIdx (n : ℕ) (τ : WithTop ℝ≥0) : ℕ :=
  ⌈Shared.stopAt (n : ℝ≥0) τ * 2 ^ n⌉₊

lemma stopAt_le (t : ℝ≥0) (τ : WithTop ℝ≥0) : Shared.stopAt t τ ≤ t := by
  cases τ with
  | top => exact le_rfl
  | coe r => exact min_le_left _ _

lemma gridIdx_le (n : ℕ) (τ : WithTop ℝ≥0) : gridIdx n τ ≤ ⌈(n : ℝ≥0) * 2 ^ n⌉₊ := by
  unfold gridIdx
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (stopAt_le _ _) (by positivity))

lemma gridIdx_stopping {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) :
    IsStoppingTime (gridFilt 𝓕 n) (fun ω => ((gridIdx n (τ ω) : ℕ) : WithTop ℕ)) := by
  intro k
  have hset : {ω | ((gridIdx n (τ ω) : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ)} =
      {ω | Shared.stopAt (n : ℝ≥0) (τ ω) ≤ grid n k} := by
    ext ω
    simp only [Set.mem_setOf_eq, gridIdx, grid]
    rw [show ∀ a b : ℕ, ((a : WithTop ℕ) ≤ (b : WithTop ℕ)) ↔ a ≤ b from fun a b => by norm_cast,
      Nat.ceil_le, le_div_iff₀ (by positivity)]
  show MeasurableSet[𝓕 (grid n k)] {ω | ((gridIdx n (τ ω) : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ)}
  rw [hset]
  by_cases hk : (n : ℝ≥0) ≤ grid n k
  · have : {ω | Shared.stopAt (n : ℝ≥0) (τ ω) ≤ grid n k} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact (stopAt_le _ _).trans hk
    rw [this]
    exact MeasurableSet.univ
  · have : {ω | Shared.stopAt (n : ℝ≥0) (τ ω) ≤ grid n k} = {ω | τ ω ≤ (grid n k : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      rcases h : τ ω with _ | r
      · simp only [Shared.stopAt]
        constructor
        · intro h'; exact absurd h' hk
        · intro h'; exact absurd h' (WithTop.not_top_le_coe _)
      · simp only [Shared.stopAt]
        constructor
        · intro h'
          rcases min_le_iff.1 h' with h'' | h''
          · exact absurd h'' hk
          · exact WithTop.coe_le_coe.2 h''
        · intro h'; exact (min_le_right _ _).trans (WithTop.coe_le_coe.1 h')
    rw [this]
    exact hτ _

end Avram2004.Canadized.AV2
namespace Avram2004.Canadized.AV2

lemma untopA_cast (k : ℕ) : (((k : ℕ) : WithTop ℕ)).untopA = k := by
  rfl

theorem value_le_of_U_supermartingale {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hL : Shared.IsSNLevy P X) (α lam p : ℝ) (hlam : 0 < lam) (z : ℝ) (hz : 0 ≤ z)
    (hsup : Supermartingale (fun (t : ℝ≥0) ω => U P X α lam p 0 (-z) t ω) 𝓕 Q)
    (hge : ∀ y : ℝ, 0 ≤ y → Real.exp y ≤ hCR P X p lam y)
    (τ : Ω → WithTop ℝ≥0) (hτ : τ ∈ Admissible 𝓕 Q) :
    ∫⁻ ω, (payoffAt (α + lam) (Shared.refl 0 (-z) X) τ ω
        + ENNReal.ofReal lam * runIntegral (α + lam) (Shared.refl 0 (-z) X) τ ω) ∂Q ≤
      ENNReal.ofReal (hCR P X p lam z) := by
  let σ : ℕ → Ω → ℝ≥0 := fun n ω => grid n (gridIdx n (τ ω))
  have hstep : ∀ n, Integrable (fun ω => U P X α lam p 0 (-z) (σ n ω) ω) Q ∧
      ∫ ω, U P X α lam p 0 (-z) (σ n ω) ω ∂Q ≤ hCR P X p lam z := by
    intro n
    let V : ℕ → Ω → ℝ := fun k ω => -U P X α lam p 0 (-z) (grid n k) ω
    have hneg := hsup.neg
    have hsub : Submartingale V (gridFilt 𝓕 n) Q :=
      ⟨fun k => hneg.1 (grid n k), fun i j hij => hneg.2.1 (grid n i) (grid n j) (grid_mono n hij),
        fun k => hneg.2.2 (grid n k)⟩
    have hπ := gridIdx_stopping 𝓕 τ hτ.1 n
    have hbdd : ∀ ω, ((gridIdx n (τ ω) : ℕ) : WithTop ℕ) ≤ ((⌈(n : ℝ≥0) * 2 ^ n⌉₊ : ℕ) : WithTop ℕ) :=
      fun ω => by exact_mod_cast gridIdx_le n (τ ω)
    have hmono : ∫ ω, stoppedValue V (fun _ => ((0 : ℕ) : WithTop ℕ)) ω ∂Q ≤
        ∫ ω, stoppedValue V (fun ω => ((gridIdx n (τ ω) : ℕ) : WithTop ℕ)) ω ∂Q :=
      hsub.expected_stoppedValue_mono (isStoppingTime_const (gridFilt 𝓕 n) 0) hπ
        (fun ω => WithTop.coe_le_coe.2 (Nat.zero_le _)) hbdd
    have hint := integrable_stoppedValue ℕ hπ (fun k => hsub.2.2 k) hbdd
    have e1 : stoppedValue V (fun _ => ((0 : ℕ) : WithTop ℕ)) = fun _ => -hCR P X p lam z := by
      funext ω
      have hg0 : grid n 0 = 0 := by simp [grid]
      simp only [stoppedValue, V, untopA_cast, hg0]
      rw [U_zero hL α lam p z hz ω]
    have e2 : stoppedValue V (fun ω => ((gridIdx n (τ ω) : ℕ) : WithTop ℕ)) =
        fun ω => -U P X α lam p 0 (-z) (σ n ω) ω := by
      funext ω
      simp only [stoppedValue, V, untopA_cast, σ]
    rw [e1, e2] at hmono
    rw [e2] at hint
    have hint' : Integrable (fun ω => U P X α lam p 0 (-z) (σ n ω) ω) Q := by
      simpa using hint.neg
    refine ⟨hint', ?_⟩
    beta_reduce at hmono
    rw [integral_neg, integral_const, probReal_univ, one_smul, integral_neg] at hmono
    linarith
  have hptw : ∀ᵐ ω ∂Q, payoffAt (α + lam) (Shared.refl 0 (-z) X) τ ω
      + ENNReal.ofReal lam * runIntegral (α + lam) (Shared.refl 0 (-z) X) τ ω ≤
      liminf (fun n => ENNReal.ofReal (U P X α lam p 0 (-z) (σ n ω) ω)) atTop := by
    filter_upwards [hτ.2] with ω hω
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hω
    rw [payoffAt_some _ _ τ ω T hT.symm, runIntegral_some hL 0 (-z) ω _ τ T hT.symm]
    have hev : ∀ᶠ n in atTop, σ n ω = grid n ⌈T * 2 ^ n⌉₊ := by
      obtain ⟨N, hN⟩ := exists_nat_ge T
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [σ, gridIdx, ← hT, Shared.stopAt]
      rw [min_eq_right (hN.trans (by exact_mod_cast hn))]
    have hσlim : Tendsto (fun n => σ n ω) atTop (𝓝[≥] T) :=
      (grid_tendsto T).congr' (hev.mono fun n hn => hn.symm)
    have hc : ContinuousWithinAt
        (fun t : ℝ≥0 => Real.exp (-(α + lam) * (t : ℝ) + Shared.refl 0 (-z) X t ω)) (Set.Ici T) T :=
      Real.continuous_exp.continuousAt.comp_continuousWithinAt
        ((continuousWithinAt_const.mul NNReal.continuous_coe.continuousWithinAt).add
          (refl_rc hL 0 (-z) ω T))
    have hg := ((ENNReal.continuous_ofReal.tendsto _).comp (hc.tendsto.comp hσlim)).add
      (tendsto_const_nhds (x := ENNReal.ofReal lam * ENNReal.ofReal (∫ u in (0 : ℝ)..(T : ℝ),
        Real.exp (-(α + lam) * u + Shared.refl 0 (-z) X u.toNNReal ω))))
    rw [← hg.liminf_eq]
    exact Filter.liminf_le_liminf (hev.mono fun n hn =>
      U_ge hL α lam p hlam.le hge 0 (-z) ω T (σ n ω) (by rw [hn]; exact grid_ceil_ge n T))
  calc ∫⁻ ω, (payoffAt (α + lam) (Shared.refl 0 (-z) X) τ ω
        + ENNReal.ofReal lam * runIntegral (α + lam) (Shared.refl 0 (-z) X) τ ω) ∂Q
      ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal (U P X α lam p 0 (-z) (σ n ω) ω)) atTop ∂Q :=
        lintegral_mono_ae hptw
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (U P X α lam p 0 (-z) (σ n ω) ω) ∂Q) atTop :=
        lintegral_liminf_le' (fun n => (hstep n).1.aemeasurable.ennreal_ofReal)
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (hCR P X p lam z)) atTop := by
        refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hstep n).1
          (Filter.Eventually.of_forall fun ω => U_nonneg hL α lam p hlam.le hge 0 (-z) ω _)]
        exact ENNReal.ofReal_le_ofReal (hstep n).2
    _ = ENNReal.ofReal (hCR P X p lam z) := liminf_const _

end Avram2004.Canadized.AV2
namespace Avram2004.Canadized.AV1

def Dq (q : ℝ≥0) : Set ℝ≥0 := {q} ∪ {r | r ≤ q ∧ ∃ x : ℚ, (r : ℝ) = x}

lemma Dq_countable (q : ℝ≥0) : (Dq q).Countable := by
  refine (Set.countable_singleton q).union ?_
  refine ((Set.countable_range (fun x : ℚ => (x : ℝ).toNNReal))).mono ?_
  rintro r ⟨-, x, hx⟩
  exact ⟨x, show (x : ℝ).toNNReal = r by rw [← hx, Real.toNNReal_coe]⟩

lemma Dq_sub (q : ℝ≥0) : Dq q ⊆ Set.Icc 0 q := by
  rintro r (hr | ⟨hr, -⟩)
  · rw [Set.mem_singleton_iff.1 hr]; exact ⟨zero_le, le_rfl⟩
  · exact ⟨zero_le, hr⟩

lemma exists_Dq_near (q u : ℝ≥0) (huq : u < q) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r ∈ Dq q, u < r ∧ (r : ℝ) < u + δ := by
  have h1 : (u : ℝ) < min (q : ℝ) (u + δ) := lt_min (by exact_mod_cast huq) (by linarith)
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn h1
  have hx0 : (0 : ℝ) ≤ x := le_trans u.coe_nonneg hx1.le
  refine ⟨(x : ℝ).toNNReal, Or.inr ⟨?_, x, Real.coe_toNNReal _ hx0⟩, ?_, ?_⟩
  · rw [Real.toNNReal_le_iff_le_coe]; exact (hx2.trans_le (min_le_left _ _)).le
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx0]; exact hx1
  · rw [Real.coe_toNNReal _ hx0]; exact hx2.trans_le (min_le_right _ _)

lemma sup_eq_Dq (g : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt g (Set.Ici s) s)
    (hl : ∀ s : ℝ≥0, 0 < s → ∃ l, Tendsto g (𝓝[<] s) (𝓝 l)) (q : ℝ≥0) :
    sSup (g '' Set.Icc 0 q) = sSup (g '' Dq q) := by
  have hbdd := PathCR.cadlag_bddAbove g hr hl q
  have hne : (g '' Dq q).Nonempty := ⟨g q, q, Or.inl rfl, rfl⟩
  have hbdd' : BddAbove (g '' Dq q) := hbdd.mono (Set.image_mono (Dq_sub q))
  apply le_antisymm
  · apply csSup_le (PathCR.supIcc_nonempty g q)
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.2 with huq | huq
    · rw [huq]; exact le_csSup hbdd' ⟨q, Or.inl rfl, rfl⟩
    · apply le_of_forall_pos_lt_add
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hr u) ε hε
      obtain ⟨r, hrD, hur, hrδ⟩ := exists_Dq_near q u huq δ hδ
      have hd : dist r u < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hur.le))]
        linarith
      have := hδ' (show r ∈ Set.Ici u from hur.le) hd
      rw [Real.dist_eq, abs_lt] at this
      have := le_csSup hbdd' ⟨r, hrD, rfl⟩
      linarith
  · exact csSup_le_csSup hbdd hne (Set.image_mono (Dq_sub q))

lemma measurable_sup {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (x : ℝ) (q : ℝ≥0) :
    Measurable[𝓕 q] (fun ω => sSup ((fun u => x + X u ω) '' Set.Icc 0 q)) := by
  have hL := hX.isSNLevy
  have heq : (fun ω => sSup ((fun u => x + X u ω) '' Set.Icc 0 q)) =
      fun ω => ⨆ d : Dq q, x + X d ω := by
    funext ω
    rw [sup_eq_Dq _ (AV2.path_rc hL x ω) (AV2.path_ll hL x ω) q, Set.image_eq_range]
    rfl
  rw [heq]
  have : Countable (Dq q) := (Dq_countable q).to_subtype
  refine Measurable.iSup fun d => ?_
  have hd : (d : ℝ≥0) ≤ q := (Dq_sub q d.2).2
  exact measurable_const.add ((hX.adapted d).mono (𝓕.mono hd) le_rfl)

lemma measurable_refl {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (s0 x : ℝ) (q : ℝ≥0) :
    Measurable[𝓕 q] (fun ω => Shared.refl s0 x X q ω) := by
  unfold Shared.refl Shared.runMax
  exact (measurable_const.max (measurable_sup 𝓕 P X hX x q)).sub
    (measurable_const.add (hX.adapted q))

lemma sInf_mem_level (F : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt F (Set.Ici s) s) (k : ℝ)
    (hne : {t | k ≤ F t}.Nonempty) : k ≤ F (sInf {t | k ≤ F t}) := by
  by_contra hcon
  replace hcon := not_le.mp hcon
  set s := sInf {t | k ≤ F t}
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hr s) (k - F s) (by linarith)
  have hlt : s < s + δ.toNNReal := by
    have : (0 : ℝ≥0) < δ.toNNReal := Real.toNNReal_pos.2 hδ
    exact lt_add_of_pos_right s this
  obtain ⟨u, hu, hus⟩ := exists_lt_of_csInf_lt hne hlt
  have hsu : s ≤ u := csInf_le (OrderBot.bddBelow _) hu
  have hd : dist u s < δ := by
    rw [NNReal.dist_eq]
    have h1 : (s : ℝ) ≤ u := by exact_mod_cast hsu
    have h2 : (u : ℝ) < s + δ := by
      have := (NNReal.coe_lt_coe.2 hus)
      rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at this
      exact this
    rw [abs_of_nonneg (by linarith)]
    linarith
  have := hδ' (show u ∈ Set.Ici s from hsu) hd
  rw [Real.dist_eq, abs_lt] at this
  have hu' : k ≤ F u := hu
  linarith

lemma uniform_gap (F : ℝ≥0 → ℝ) (hr : ∀ s, ContinuousWithinAt F (Set.Ici s) s)
    (hl : ∀ s : ℝ≥0, 0 < s → ∀ c, F s < c → ∀ᶠ u in 𝓝[<] s, F u < c) (k : ℝ)
    {K : Set ℝ≥0} (hK : IsCompact K) (hlt : ∀ s ∈ K, F s < k) :
    ∃ ε > 0, ∀ s ∈ K, F s ≤ k - ε := by
  refine hK.induction_on (p := fun S => ∃ ε > 0, ∀ s ∈ S, F s ≤ k - ε) ⟨1, one_pos, by simp⟩
    ?_ ?_ ?_
  · rintro S T hST ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun s hs => h s (hST hs)⟩
  · rintro S T ⟨ε, hε, h⟩ ⟨η, hη, h'⟩
    refine ⟨min ε η, lt_min hε hη, fun s hs => ?_⟩
    rcases hs with hs | hs
    · linarith [h s hs, min_le_left ε η]
    · linarith [h' s hs, min_le_right ε η]
  · intro x hx
    have hFx := hlt x hx
    set c := (F x + k) / 2
    have hc : F x < c := by simp only [c]; linarith
    have h1 : ∀ᶠ u in 𝓝[≥] x, F u < c := (hr x).eventually_lt_const hc
    have h2 : ∀ᶠ u in 𝓝[<] x, F u < c := by
      rcases (show (0 : ℝ≥0) ≤ x from zero_le).eq_or_lt with h0 | h0
      · have : Set.Iio x = ∅ := by ext u; simp [← h0]
        rw [this, nhdsWithin_empty]
        exact Filter.eventually_bot
      · exact hl x h0 c hc
    have h3 : ∀ᶠ u in 𝓝 x, F u < c := by
      rw [← nhdsLT_sup_nhdsGE]
      exact Filter.eventually_sup.2 ⟨h2, h1⟩
    refine ⟨{u | F u < c}, mem_nhdsWithin_of_mem_nhds h3, k - c, by simp only [c]; linarith,
      fun s hs => ?_⟩
    have : F s < c := hs
    linarith

lemma refl_left_usc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (s0 x : ℝ) (ω : Ω) (s : ℝ≥0) (hs : 0 < s) (c : ℝ)
    (hc : Shared.refl s0 x X s ω < c) :
    ∀ᶠ u in 𝓝[<] s, Shared.refl s0 x X u ω < c := by
  obtain ⟨l, hl⟩ := hX.left_limits ω s hs
  haveI : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hjump : X s ω ≤ l := by
    have := hX.no_positive_jumps ω s hs
    rwa [leftLim_eq_of_tendsto hl] at this
  have hM : ∀ u ≤ s, Shared.runMax s0 x X u ω ≤ Shared.runMax s0 x X s ω := by
    intro u hu
    unfold Shared.runMax
    exact max_le_max_left s0
      (PathCR.supIcc_mono _ (AV2.path_rc hX x ω) (AV2.path_ll hX x ω) hu)
  have hlim : Tendsto (fun u => Shared.runMax s0 x X s ω - (x + X u ω)) (𝓝[<] s)
      (𝓝 (Shared.runMax s0 x X s ω - (x + l))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.add hl)
  have hlt : Shared.runMax s0 x X s ω - (x + l) < c := by
    unfold Shared.refl at hc
    linarith
  filter_upwards [hlim.eventually_lt_const hlt, self_mem_nhdsWithin] with u hu hus
  unfold Shared.refl
  have := hM u (le_of_lt hus)
  linarith

theorem tau_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (z k : ℝ) :
    IsStoppingTime 𝓕 (Shared.tau 0 (-z) X k) := by
  have hL := hX.isSNLevy
  intro t
  have hset : {ω | Shared.tau 0 (-z) X k ω ≤ t} =
      ⋂ j : ℕ, ⋃ q ∈ Dq t, {ω | k - 1 / ((j : ℝ) + 1) < Shared.refl 0 (-z) X q ω} := by
    ext ω
    have hnn := AV2.refl_nonneg hL 0 (-z) ω
    have hS : ∀ s, Shared.refl 0 (-z) X s ω ∉ Set.Ico 0 k ↔ k ≤ Shared.refl 0 (-z) X s ω := by
      intro s
      simp only [Set.mem_Ico, not_and, not_lt]
      exact ⟨fun h => h (hnn s), fun h _ => h⟩
    have htau : Shared.tau 0 (-z) X k ω = ⨅ s ∈ {s | k ≤ Shared.refl 0 (-z) X s ω}, (s : WithTop ℝ≥0) := by
      unfold Shared.tau
      congr 1
      funext s
      simp only [Set.mem_setOf_eq, hS]
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro hτ j
      have hne : {s | k ≤ Shared.refl 0 (-z) X s ω}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [htau, hemp] at hτ
        simp only [Set.mem_empty_iff_false, iInf_false, iInf_top, top_le_iff,
          WithTop.coe_ne_top] at hτ
      set s := sInf {s | k ≤ Shared.refl 0 (-z) X s ω}
      have hsS : k ≤ Shared.refl 0 (-z) X s ω :=
        sInf_mem_level _ (AV2.refl_rc hL 0 (-z) ω) k hne
      have hst : s ≤ t := by
        have h1 : Shared.tau 0 (-z) X k ω ≤ (s : WithTop ℝ≥0) := by
          rw [htau]; exact iInf₂_le s hsS
        have h2 : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ Shared.tau 0 (-z) X k ω := by
          rw [htau]
          exact le_iInf₂ fun u hu => WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hu)
        exact WithTop.coe_le_coe.1 (h2.trans hτ)
      have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      rcases eq_or_lt_of_le hst with hst | hst
      · exact ⟨t, Or.inl rfl, by rw [← hst]; linarith⟩
      · obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (AV2.refl_rc hL 0 (-z) ω s) _ hj
        obtain ⟨r, hrD, hsr, hrδ⟩ := exists_Dq_near t s hst δ hδ
        refine ⟨r, hrD, ?_⟩
        have hd : dist r s < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsr.le))]
          linarith
        have := hδ' (show r ∈ Set.Ici s from hsr.le) hd
        rw [Real.dist_eq, abs_lt] at this
        linarith
    · intro h
      by_contra hτ
      have hall : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, Shared.refl 0 (-z) X s ω < k := by
        intro s hs
        by_contra hks
        apply hτ
        have : Shared.tau 0 (-z) X k ω ≤ (s : WithTop ℝ≥0) := by
          rw [htau]; exact iInf₂_le s (show k ≤ Shared.refl 0 (-z) X s ω from not_lt.mp hks)
        exact this.trans (WithTop.coe_le_coe.2 hs.2)
      obtain ⟨ε, hε, hgap⟩ := uniform_gap _ (AV2.refl_rc hL 0 (-z) ω)
        (fun s hs c hc => refl_left_usc hL 0 (-z) ω s hs c hc) k isCompact_Icc hall
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, hkq⟩ := h j
      have := hgap q (Dq_sub t hq)
      have hj' : 1 / ((j : ℝ) + 1) < ε := hj
      linarith
  rw [hset]
  refine MeasurableSet.iInter fun j => MeasurableSet.biUnion (Dq_countable t) fun q hq => ?_
  have hqt : q ≤ t := (Dq_sub t hq).2
  exact 𝓕.mono hqt _ (measurable_refl 𝓕 P X hX 0 (-z) q measurableSet_Ioi)

end Avram2004.Canadized.AV1
namespace Avram2004.Canadized.AV1

lemma exists_rat_right (u : ℝ≥0) (b : ℝ) (hub : (u : ℝ) < b) :
    ∃ x : ℚ, u < (x : ℝ).toNNReal ∧ (((x : ℝ).toNNReal : ℝ≥0) : ℝ) < b := by
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn hub
  have hx0 : (0 : ℝ) ≤ x := le_trans u.coe_nonneg hx1.le
  refine ⟨x, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx0]; exact hx1
  · rw [Real.coe_toNNReal _ hx0]; exact hx2

lemma indep_inter {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (s t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) {B : Set ℝ} (hB : MeasurableSet B) :
    P ({ω | X (s + t) ω - X s ω ∈ B} ∩ A) = P {ω | X (s + t) ω - X s ω ∈ B} * P A :=
  (Indep_iff _ _ P).1 (hX.indep_past s t) _ _ ⟨B, hB, rfl⟩ hA

lemma exists_neg_increment {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) :
    ∃ L : ℝ≥0, ∃ ε > 0, 0 < P {ω | X L ω < -ε} := by
  by_contra hcon
  have hcon' : ∀ (L : ℝ≥0) (ε : ℝ), 0 < ε → P {ω | X L ω < -ε} = 0 := fun L ε hε =>
    nonpos_iff_eq_zero.1 (not_lt.1 fun h => hcon ⟨L, ε, hε, h⟩)
  have h0 : ∀ L : ℝ≥0, P {ω | X L ω < 0} = 0 := by
    intro L
    have : {ω | X L ω < 0} = ⋃ n : ℕ, {ω | X L ω < -(1 / ((n : ℝ) + 1))} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 h)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [this]
    exact measure_iUnion_null fun n => hcon' L _ (by positivity)
  apply hX.isSNLevy.not_ae_monotone
  have hpair : ∀ᵐ ω ∂P, ∀ ab : ℚ × ℚ, ((ab.1 : ℝ).toNNReal ≤ (ab.2 : ℝ).toNNReal) →
      X (ab.1 : ℝ).toNNReal ω ≤ X (ab.2 : ℝ).toNNReal ω := by
    rw [ae_all_iff]
    intro ab
    by_cases hst : (ab.1 : ℝ).toNNReal ≤ (ab.2 : ℝ).toNNReal
    · have hid := hX.isSNLevy.stationary_increments (ab.1 : ℝ).toNNReal
        ((ab.2 : ℝ).toNNReal - (ab.1 : ℝ).toNNReal)
      rw [add_tsub_cancel_of_le hst] at hid
      have hm := hid.measure_mem_eq (measurableSet_Iio (a := (0 : ℝ)))
      have hnull : P {ω | X (ab.2 : ℝ).toNNReal ω - X (ab.1 : ℝ).toNNReal ω < 0} = 0 := by
        rw [show {ω | X (ab.2 : ℝ).toNNReal ω - X (ab.1 : ℝ).toNNReal ω < 0} =
          (fun ω => X (ab.2 : ℝ).toNNReal ω - X (ab.1 : ℝ).toNNReal ω) ⁻¹' Set.Iio 0 from rfl, hm]
        exact h0 _
      rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) hnull
      simp only [Set.mem_setOf_eq, not_forall, not_le] at hω ⊢
      obtain ⟨-, h⟩ := hω
      linarith
    · exact Filter.Eventually.of_forall fun ω h => absurd h hst
  filter_upwards [hpair] with ω hω
  intro s t hst
  by_contra hlt
  replace hlt := not_le.mp hlt
  rcases eq_or_lt_of_le hst with h | h
  · rw [h] at hlt; exact lt_irrefl _ hlt
  set η := (X s ω - X t ω) / 3 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousWithinAt_iff.1 (hX.isSNLevy.right_continuous ω s) η hηpos
  obtain ⟨δ2, hδ2, hδ2'⟩ := Metric.continuousWithinAt_iff.1 (hX.isSNLevy.right_continuous ω t) η hηpos
  have hs1 : (s : ℝ) < min (t : ℝ) (s + δ1) := lt_min (by exact_mod_cast h) (by linarith)
  obtain ⟨x1, hx1a, hx1b⟩ := exists_rat_right s _ hs1
  obtain ⟨x2, hx2a, hx2b⟩ := exists_rat_right t ((t : ℝ) + δ2) (by linarith)
  have h12 : (x1 : ℝ).toNNReal ≤ (x2 : ℝ).toNNReal := by
    have : (((x1 : ℝ).toNNReal : ℝ≥0) : ℝ) < t := hx1b.trans_le (min_le_left _ _)
    have h' : (t : ℝ) < (((x2 : ℝ).toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast hx2a
    exact_mod_cast (this.trans h').le
  have hmono := hω (x1, x2) h12
  have hd1 : dist (x1 : ℝ).toNNReal s < δ1 := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hx1a.le))]
    have := hx1b.trans_le (min_le_right _ _)
    linarith
  have hd2 : dist (x2 : ℝ).toNNReal t < δ2 := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hx2a.le))]
    linarith
  have e1 := hδ1' (show (x1 : ℝ).toNNReal ∈ Set.Ici s from hx1a.le) hd1
  have e2 := hδ2' (show (x2 : ℝ).toNNReal ∈ Set.Ici t from hx2a.le) hd2
  rw [Real.dist_eq, abs_lt] at e1 e2
  simp only at hmono
  linarith

lemma exists_big_drop {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (k : ℝ) : ∃ L : ℝ≥0, 0 < P {ω | X L ω < -k} := by
  obtain ⟨L0, ε, hε, hδ⟩ := exists_neg_increment 𝓕 P X hX
  set δ := P {ω | X L0 ω < -ε}
  have hstep : ∀ j : ℕ, δ ^ j ≤ P {ω | X ((j : ℝ≥0) * L0) ω ≤ -((j : ℝ) * ε)} := by
    intro j
    induction j with
    | zero =>
      have : {ω | X ((0 : ℕ) * L0) ω ≤ -(((0 : ℕ) : ℝ) * ε)} = Set.univ := by
        ext ω
        simp [hX.isSNLevy.start_zero ω]
      rw [this, measure_univ, pow_zero]
    | succ j ih =>
      have hA : MeasurableSet[𝓕 ((j : ℝ≥0) * L0)] {ω | X ((j : ℝ≥0) * L0) ω ≤ -((j : ℝ) * ε)} :=
        hX.adapted _ measurableSet_Iic
      have hind := indep_inter 𝓕 P X hX ((j : ℝ≥0) * L0) L0 hA (measurableSet_Iio (a := -ε))
      have hid := hX.isSNLevy.stationary_increments ((j : ℝ≥0) * L0) L0
      have hB : P {ω | X ((j : ℝ≥0) * L0 + L0) ω - X ((j : ℝ≥0) * L0) ω ∈ Set.Iio (-ε)} = δ :=
        hid.measure_mem_eq measurableSet_Iio
      have hsub : {ω | X ((j : ℝ≥0) * L0 + L0) ω - X ((j : ℝ≥0) * L0) ω ∈ Set.Iio (-ε)} ∩
          {ω | X ((j : ℝ≥0) * L0) ω ≤ -((j : ℝ) * ε)} ⊆
          {ω | X (((j + 1 : ℕ) : ℝ≥0) * L0) ω ≤ -(((j + 1 : ℕ) : ℝ) * ε)} := by
        rintro ω ⟨h1, h2⟩
        simp only [Set.mem_setOf_eq, Set.mem_Iio] at h1 h2 ⊢
        have ht : ((j + 1 : ℕ) : ℝ≥0) * L0 = (j : ℝ≥0) * L0 + L0 := by push_cast; ring
        rw [ht]
        push_cast
        nlinarith
      calc δ ^ (j + 1) = δ * δ ^ j := by rw [pow_succ, mul_comm]
        _ ≤ δ * P {ω | X ((j : ℝ≥0) * L0) ω ≤ -((j : ℝ) * ε)} := by gcongr
        _ = P _ := by rw [← hB, ← hind]
        _ ≤ _ := measure_mono hsub
  obtain ⟨n, hn⟩ := exists_nat_gt (k / ε)
  refine ⟨(n : ℝ≥0) * L0, ?_⟩
  have hpos : 0 < δ ^ n := ENNReal.pow_pos hδ n
  refine hpos.trans_le ((hstep n).trans (measure_mono fun ω hω => ?_))
  simp only [Set.mem_setOf_eq] at hω ⊢
  have : k < (n : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hn
  linarith

lemma esscher_apply {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (P Q : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (r : ℝ) (hQ : Shared.IsEsscher 𝓕 P Q X r) (T : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[𝓕 T] A) :
    Q A = ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (Real.exp (X T ω - r * (T : ℝ)))) ω ∂P := by
  have h := congrArg (fun μ => μ A) (hQ T)
  rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA,
    withDensity_apply _ (𝓕.le T _ hA)] at h
  rw [h, lintegral_indicator (𝓕.le T _ hA)]

theorem tau_ae_finite {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (r : ℝ) (hQ : Shared.IsEsscher 𝓕 P Q X r) (z k : ℝ) :
    ∀ᵐ ω ∂Q, Shared.tau 0 (-z) X k ω ≠ ⊤ := by
  have hL := hX.isSNLevy
  obtain ⟨L, hpos⟩ := exists_big_drop 𝓕 P X hX k
  let w : ℝ≥0 → Ω → ℝ≥0∞ := fun T ω => ENNReal.ofReal (Real.exp (X T ω - r * (T : ℝ)))
  let D : ℕ → Ω → ℝ := fun j ω => X ((j : ℝ≥0) * L + L) ω - X ((j : ℝ≥0) * L) ω
  let A : ℕ → Set Ω := fun n => ⋂ j ∈ Finset.range n, {ω | -k ≤ D j ω}
  let c : ℝ≥0∞ := ∫⁻ ω, {ω | -k ≤ X L ω}.indicator (w L) ω ∂P
  have hwm : ∀ T, Measurable[𝓕 T] (w T) := fun T =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hX.adapted T).sub measurable_const))
  have hAm : ∀ n : ℕ, MeasurableSet[𝓕 ((n : ℝ≥0) * L)] (A n) := by
    intro n
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hjn : (j : ℝ≥0) * L + L ≤ (n : ℝ≥0) * L := by
      have : j + 1 ≤ n := Finset.mem_range.1 hj
      have h' : ((j : ℝ≥0) + 1) * L ≤ (n : ℝ≥0) * L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast this) zero_le
      linarith [h', show ((j : ℝ≥0) + 1) * L = (j : ℝ≥0) * L + L by ring]
    have hjn' : (j : ℝ≥0) * L ≤ (n : ℝ≥0) * L := le_trans le_self_add hjn
    have h1 := (hX.adapted ((j : ℝ≥0) * L + L)).mono (𝓕.mono hjn) le_rfl
    have h2 := (hX.adapted ((j : ℝ≥0) * L)).mono (𝓕.mono hjn') le_rfl
    exact (h1.sub h2) measurableSet_Ici
  have hQA : ∀ n, Q (A n) = c ^ n := by
    intro n
    induction n with
    | zero =>
      have : A 0 = Set.univ := by simp [A]
      rw [this, measure_univ, pow_zero]
    | succ n ih =>
      rw [esscher_apply 𝓕 P Q X r hQ _ (hAm (n + 1))]
      rw [esscher_apply 𝓕 P Q X r hQ _ (hAm n)] at ih
      set G : Ω → ℝ≥0∞ := fun ω => {x : ℝ | -k ≤ x}.indicator
        (fun x => ENNReal.ofReal (Real.exp (x - r * (L : ℝ)))) (D n ω)
      have hfac : (A (n + 1)).indicator (fun ω => ENNReal.ofReal (Real.exp
          (X (((n + 1 : ℕ) : ℝ≥0) * L) ω - r * ((((n + 1 : ℕ) : ℝ≥0) * L : ℝ≥0) : ℝ)))) =
          fun ω => (A n).indicator (fun ω => ENNReal.ofReal (Real.exp
            (X ((n : ℝ≥0) * L) ω - r * (((n : ℝ≥0) * L : ℝ≥0) : ℝ)))) ω * G ω := by
        funext ω
        have hA1 : A (n + 1) = A n ∩ {ω | -k ≤ D n ω} := by
          simp only [A, Finset.range_add_one, Finset.mem_insert, Set.iInter_iInter_eq_or_left]
          rw [Set.inter_comm]
        have ht : ((n + 1 : ℕ) : ℝ≥0) * L = (n : ℝ≥0) * L + L := by push_cast; ring
        rw [hA1]
        simp only [G, Set.indicator, Set.mem_inter_iff, Set.mem_setOf_eq]
        by_cases h1 : ω ∈ A n
        · by_cases h2 : -k ≤ D n ω
          · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← Real.exp_add, ht]
            congr 2
            simp only [D]
            push_cast
            ring
          · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero]
        · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
      rw [hfac]
      have hGm : Measurable[MeasurableSpace.comap (D n) inferInstance] G := by
        have hh : Measurable ({x : ℝ | -k ≤ x}.indicator
            (fun x => ENNReal.ofReal (Real.exp (x - r * (L : ℝ))))) :=
          (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_id.sub measurable_const))).indicator measurableSet_Ici
        exact hh.comp (comap_measurable (D n))
      have hFm : Measurable[𝓕 ((n : ℝ≥0) * L)] ((A n).indicator (fun ω => ENNReal.ofReal
          (Real.exp (X ((n : ℝ≥0) * L) ω - r * (((n : ℝ≥0) * L : ℝ≥0) : ℝ))))) :=
        (hwm _).indicator (hAm n)
      have hcomap_le : MeasurableSpace.comap (D n) inferInstance ≤ m :=
        (measurable_iff_comap_le.1 ((hX.isSNLevy.measurable _).sub (hX.isSNLevy.measurable _)))
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (𝓕.le _)
        hcomap_le (hX.indep_past ((n : ℝ≥0) * L) L).symm hFm hGm, ih, pow_succ]
      congr 1
      have hh : Measurable ({x : ℝ | -k ≤ x}.indicator
          (fun x => ENNReal.ofReal (Real.exp (x - r * (L : ℝ))))) :=
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_id.sub measurable_const))).indicator measurableSet_Ici
      have hid := (hX.isSNLevy.stationary_increments ((n : ℝ≥0) * L) L).comp hh
      exact hid.lintegral_eq

  have hsum : c + ∫⁻ ω, {ω | X L ω < -k}.indicator (w L) ω ∂P = 1 := by
    have hm : Measurable (w L) := (hwm L).mono (𝓕.le L) le_rfl
    have hS : MeasurableSet {ω | -k ≤ X L ω} := (hL.measurable L) measurableSet_Ici
    rw [← lintegral_add_left ((hm.indicator hS))]
    have : (fun ω => {ω | -k ≤ X L ω}.indicator (w L) ω + {ω | X L ω < -k}.indicator (w L) ω) =
        w L := by
      funext ω
      simp only [Set.indicator, Set.mem_setOf_eq]
      by_cases h : -k ≤ X L ω
      · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
      · rw [if_neg h, if_pos (not_le.mp h), zero_add]
    rw [this]
    have h1 := esscher_apply 𝓕 P Q X r hQ L (MeasurableSet.univ)
    rw [measure_univ, Set.indicator_univ] at h1
    exact h1.symm
  have hd : ∫⁻ ω, {ω | X L ω < -k}.indicator (w L) ω ∂P ≠ 0 := by
    intro h0
    have hm : Measurable ({ω | X L ω < -k}.indicator (w L)) :=
      ((hwm L).mono (𝓕.le L) le_rfl).indicator ((hL.measurable L) measurableSet_Iio)
    rw [lintegral_eq_zero_iff hm] at h0
    apply hpos.ne'
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h0)
    simp only [Set.mem_setOf_eq, Pi.zero_apply] at hω ⊢
    rw [Set.indicator_of_mem (show ω ∈ {ω | X L ω < -k} from hω)]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hc1 : c < 1 := by
    rw [← hsum]
    exact ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_of_le_of_eq le_self_add hsum)) hd

  have hinc : ∀ n, {ω | ¬ Shared.tau 0 (-z) X k ω ≠ ⊤} ⊆ A n := by
    intro n ω hω
    simp only [ne_eq, not_not, Set.mem_setOf_eq] at hω
    simp only [A, Set.mem_iInter, Set.mem_setOf_eq]
    intro j _
    by_contra hDj
    replace hDj := not_le.mp hDj
    have hY : k ≤ Shared.refl 0 (-z) X ((j : ℝ≥0) * L + L) ω := by
      unfold Shared.refl Shared.runMax
      have h1 := PathCR.le_supIcc _ (AV2.path_rc hL (-z) ω) (AV2.path_ll hL (-z) ω)
        (show (j : ℝ≥0) * L ≤ (j : ℝ≥0) * L + L from le_self_add)
      have h2 := le_max_right (0 : ℝ) (sSup ((fun u => -z + X u ω) '' Set.Icc 0 ((j : ℝ≥0) * L + L)))
      simp only [D] at hDj
      linarith
    have hle : Shared.tau 0 (-z) X k ω ≤ (((j : ℝ≥0) * L + L : ℝ≥0) : WithTop ℝ≥0) := by
      unfold Shared.tau
      refine iInf₂_le _ ?_
      simp only [Set.mem_setOf_eq, Set.mem_Ico, not_and, not_lt]
      exact fun _ => hY
    rw [hω] at hle
    exact WithTop.not_top_le_coe _ hle
  rw [ae_iff]
  refine le_antisymm ?_ zero_le
  refine ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc1) fun n => ?_
  rw [← hQA n]
  exact measure_mono (hinc n)

end Avram2004.Canadized.AV1

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Avram2004.H48e

lemma scaleFun_props (φ : ℝ → ℝ) (q : ℝ) :
    (∀ x, 0 ≤ Avram2004.Shared.scaleFun φ q x) ∧
      (∀ x ≤ 0, Avram2004.Shared.scaleFun φ q x = 0) := by
  unfold Avram2004.Shared.scaleFun
  split_ifs with h
  · exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
  · exact ⟨fun _ => by simp, fun _ _ => by simp⟩

lemma Iic_eq_interval (Wf : ℝ → ℝ) (hWz : ∀ x ≤ 0, Wf x = 0) (x : ℝ) :
    ∫ y in Set.Iic x, Wf y = ∫ y in Set.Ioc 0 x, Wf y := by
  calc ∫ y in Set.Iic x, Wf y = ∫ y in Set.Iic x, (Set.Ioi (0:ℝ)).indicator Wf y := by
        congr 1; funext y
        by_cases hy : (0:ℝ) < y
        · simp [Set.indicator_of_mem (Set.mem_Ioi.2 hy)]
        · rw [Set.indicator_of_notMem (by simpa using hy), hWz y (not_lt.1 hy)]
    _ = ∫ y in Set.Iic x ∩ Set.Ioi 0, Wf y := setIntegral_indicator measurableSet_Ioi
    _ = _ := by
        rw [Set.inter_comm, Set.Ioi_inter_Iic]

lemma interval_eq_Ioc (Wf : ℝ → ℝ) (hWz : ∀ x ≤ 0, Wf x = 0) (x : ℝ) :
    ∫ y in (0:ℝ)..x, Wf y = ∫ y in Set.Ioc 0 x, Wf y := by
  rw [intervalIntegral]
  have : ∫ y in Set.Ioc x 0, Wf y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun y hy => hWz y hy.2)
  rw [this, sub_zero]

end Avram2004.H48e

open MeasureTheory ProbabilityTheory Filter Topology NNReal ENNReal Avram2004 Avram2004.Canadized in
theorem hIF_copy {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hS : Shared.Standing P X) (r : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) (α : ℝ) (hα : 0 < α) (η : Ω → ℝ) (lam : ℝ)
    (hη : IsExpClock 𝓕 Q η lam) (p : ℝ) (hp : p = α + lam + r)
    (z : ℝ) (hz : 0 ≤ z) :
    hCR P X p lam z =
        Real.exp z + (p - lam) * Real.exp z * ∫ y in (0 : ℝ)..(kappaLow P X p lam - z), Shared.W P X 0 p y ∧
      Real.exp z ≤ hCR P X p lam z := by
  have hlam : 0 < lam := hη.1
  have hp0 : 0 < p := by rw [hp]; linarith
  have hpl : 0 ≤ p - lam := by rw [hp]; linarith
  set Wf := Shared.scaleFun (Shared.tilt P X 0) p with hWfdef
  have hWeq : Shared.W P X 0 p = Wf := by
    funext x; simp [Shared.W, Shared.scaleFunExt, hp0.le, hWfdef]
  obtain ⟨hW0, hWz⟩ := Avram2004.H48e.scaleFun_props (Shared.tilt P X 0) p
  set x := kappaLow P X p lam - z with hx
  have hI : ∫ y in (0 : ℝ)..x, Shared.W P X 0 p y = ∫ y in Set.Ioc 0 x, Wf y := by
    rw [hWeq]; exact Avram2004.H48e.interval_eq_Ioc Wf hWz x
  have hZ : Shared.Z P X 0 p x = 1 + p * ∫ y in Set.Ioc 0 x, Wf y := by
    have : Shared.Z P X 0 p x = 1 + p * ∫ y in Set.Iic x, Shared.W P X 0 p y := rfl
    rw [this, hWeq, Avram2004.H48e.Iic_eq_interval Wf hWz x]
  have hnn : 0 ≤ ∫ y in Set.Ioc 0 x, Wf y := setIntegral_nonneg measurableSet_Ioc (fun y _ => hW0 y)
  have hh : hCR P X p lam z = Real.exp z + (p - lam) * Real.exp z * ∫ y in Set.Ioc 0 x, Wf y := by
    unfold hCR
    rw [← hx, hZ]
    field_simp
    ring
  refine ⟨by rw [hh, hI], ?_⟩
  rw [hh]
  have : 0 ≤ (p - lam) * Real.exp z * ∫ y in Set.Ioc 0 x, Wf y :=
    mul_nonneg (mul_nonneg hpl (Real.exp_pos z).le) hnn
  linarith

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Avram2004.Canadized.AsmCR

lemma kappa_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (p lam : ℝ) : 0 ≤ kappaLow P X p lam := by
  unfold kappaLow
  exact Real.sInf_nonneg (fun x hx => hx.1)

lemma scaleFun_nonpos (φ : ℝ → ℝ) (q x : ℝ) (hx : x ≤ 0) : Shared.scaleFun φ q x = 0 := by
  unfold Shared.scaleFun
  split_ifs with h
  · exact h.choose_spec.2.1 x hx
  · rfl

lemma Z_nonpos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (p x : ℝ) (hp : 0 ≤ p) (hx : x ≤ 0) : Shared.Z P X 0 p x = 1 := by
  unfold Shared.Z Shared.scaleZ
  have : ∫ z in Set.Iic x, Shared.scaleFunExt (Shared.tilt P X 0) p z = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    unfold Shared.scaleFunExt
    rw [if_pos hp]
    exact scaleFun_nonpos _ _ _ (le_trans hy hx)
  rw [this]; ring

lemma tau_zero_level {Ω : Type*} (z : ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Shared.tau 0 (-z) X 0 ω = 0 := by
  unfold Shared.tau
  apply le_antisymm
  · exact iInf₂_le (0 : ℝ≥0) (by simp)
  · exact zero_le

lemma refl_at_zero {Ω : Type*} (z : ℝ) (hz : 0 ≤ z) (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (h0 : X 0 ω = 0) : Shared.refl 0 (-z) X 0 ω = z := by
  unfold Shared.refl Shared.runMax
  have : (fun u => -z + X u ω) '' Set.Icc (0 : ℝ≥0) 0 = {-z} := by
    rw [Set.Icc_self, Set.image_singleton, h0, add_zero]
  rw [this, csSup_singleton, h0]
  rw [max_eq_left (by linarith)]
  ring

lemma crPayoff_tau_zero {Ω : Type*} (α z : ℝ) (hz : 0 ≤ z) (X : ℝ≥0 → Ω → ℝ) (η : Ω → ℝ)
    (ω : Ω) (h0 : X 0 ω = 0) :
    crPayoff α z X η (Shared.tau 0 (-z) X 0) ω = ENNReal.ofReal (Real.exp z) := by
  have hmin : minTime (Shared.tau 0 (-z) X 0) η ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
    unfold minTime
    rw [tau_zero_level]
    exact min_eq_left (zero_le)
  unfold crPayoff payoffAt
  rw [hmin]
  show ENNReal.ofReal (Real.exp (-α * ((0 : ℝ≥0) : ℝ) + Shared.refl 0 (-z) X 0 ω)) = _
  rw [refl_at_zero z hz X ω h0]
  simp

end Avram2004.Canadized.AsmCR

namespace Avram2004.Canadized.ETA

lemma measurable_eval {β : Type*} [MeasurableSpace β] (Z : ℝ≥0 → β → ℝ)
    (hZm : ∀ t, Measurable (Z t))
    (hrc : ∀ b t, ContinuousWithinAt (fun t => Z t b) (Set.Ici t) t)
    (T : β → ℝ≥0) (hT : Measurable T) : Measurable (fun b => Z (T b) b) := by
  let c : ℕ → ℕ → ℝ≥0 := fun n k => (k : ℝ≥0) / 2 ^ n
  let G : ℕ → β → ℝ := fun n b => Z (c n ⌈T b * 2 ^ n⌉₊) b
  have key : ∀ n (k : β → ℕ), Measurable k → Measurable (fun b => Z (c n (k b)) b) := by
    intro n k hk
    have h2 : Measurable (fun p : β × ℕ => Z (c n p.2) p.1) :=
      measurable_from_prod_countable_left (fun j => hZm (c n j))
    exact Measurable.comp (g := fun p : β × ℕ => Z (c n p.2) p.1) (f := fun b => (b, k b)) h2
      (measurable_id'.prodMk hk)
  have hG : ∀ n, Measurable (G n) := fun n =>
    key n (fun b => ⌈T b * 2 ^ n⌉₊) ((hT.mul_const _).nat_ceil)
  refine measurable_of_tendsto_metrizable hG ?_
  rw [tendsto_pi_nhds]
  intro b
  set v := T b
  have hlim : Tendsto (fun n => c n ⌈v * 2 ^ n⌉₊) atTop (𝓝[≥] v) := by
    have hge : ∀ n, v ≤ c n ⌈v * 2 ^ n⌉₊ := by
      intro n
      simp only [c]
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hle : ∀ n, c n ⌈v * 2 ^ n⌉₊ ≤ v + 1 / 2 ^ n := by
      intro n
      simp only [c]
      rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall hge⟩
    have h0 : Tendsto (fun n : ℕ => v + 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 (v + 0)) := by
      refine tendsto_const_nhds.add ?_
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hge hle
  exact (hrc b v).tendsto.comp hlim

lemma stopAt_top (t : ℝ≥0) : Shared.stopAt t ⊤ = t := rfl

lemma stopAt_coe (t r : ℝ≥0) : Shared.stopAt t (r : WithTop ℝ≥0) = min t r := rfl

lemma measurable_stopAt {Ω : Type*} [MeasurableSpace Ω] (τ : Ω → WithTop ℝ≥0)
    (hτ : ∀ c : ℝ≥0, MeasurableSet {ω | τ ω ≤ c}) :
    Measurable (fun q : Ω × ℝ => Shared.stopAt q.2.toNNReal (τ q.1)) := by
  refine measurable_of_Iic fun c => ?_
  have hset : (fun q : Ω × ℝ => Shared.stopAt q.2.toNNReal (τ q.1)) ⁻¹' Set.Iic c =
      {q : Ω × ℝ | q.2.toNNReal ≤ c} ∪ Prod.fst ⁻¹' {ω | τ ω ≤ c} := by
    ext ⟨ω, s⟩
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_setOf_eq]
    cases h : τ ω with
    | top =>
      have : ¬ ((⊤ : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)) := by
        intro hc
        exact (WithTop.coe_lt_top c).not_ge hc
      simp only [this, or_false]
      rfl
    | coe r =>
      have : ((r : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)) ↔ r ≤ c := WithTop.coe_le_coe
      rw [this]
      exact min_le_iff
  rw [hset]
  exact (measurableSet_le (measurable_real_toNNReal.comp measurable_snd) measurable_const).union
    (measurable_fst (hτ c))

noncomputable def Fint {Ω : Type*} (α : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (q : Ω × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-α * (Shared.stopAt q.2.toNNReal (τ q.1) : ℝ)
    + Y (Shared.stopAt q.2.toNNReal (τ q.1)) q.1))

lemma measurable_Fint {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (hYm : ∀ t, Measurable (Y t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun t => Y t ω) (Set.Ici t) t)
    (τ : Ω → WithTop ℝ≥0) (hτ : ∀ c : ℝ≥0, MeasurableSet {ω | τ ω ≤ c}) :
    Measurable (Fint α Y τ) := by
  have hT := measurable_stopAt τ hτ
  have hZ := measurable_eval (fun t (q : Ω × ℝ) => Y t q.1) (fun t => (hYm t).comp measurable_fst)
    (fun q t => hrc q.1 t) _ hT
  unfold Fint
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.mul (measurable_coe_nnreal_real.comp hT)).add hZ))

lemma crPayoff_eq {Ω : Type*} (α z : ℝ) (X : ℝ≥0 → Ω → ℝ) (η : Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    crPayoff α z X η τ ω = Fint α (Shared.refl 0 (-z) X) τ (ω, η ω) := by
  unfold crPayoff Fint
  have hm : minTime τ η ω =
      ((Shared.stopAt (η ω).toNNReal (τ ω) : ℝ≥0) : WithTop ℝ≥0) := by
    unfold minTime
    cases h : τ ω with
    | top => exact min_eq_right le_top
    | coe r =>
      show min ((r : WithTop ℝ≥0)) (((η ω).toNNReal : ℝ≥0) : WithTop ℝ≥0) =
        ((min (η ω).toNNReal r : ℝ≥0) : WithTop ℝ≥0)
      rw [← WithTop.coe_min, min_comm]
  unfold payoffAt
  rw [hm]

lemma indep_fubini {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (f : Ω → Ω') (η : Ω → ℝ) (hf : Measurable f) (hη : Measurable η)
    (hind : IndepFun f η Q) (F : Ω' × ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (f ω, η ω) ∂Q = ∫⁻ ω, ∫⁻ s, F (f ω, s) ∂(Q.map η) ∂Q := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hη.aemeasurable] at hind
  calc ∫⁻ ω, F (f ω, η ω) ∂Q = ∫⁻ q, F q ∂(Q.map (fun ω => (f ω, η ω))) :=
        (lintegral_map hF (hf.prodMk hη)).symm
    _ = ∫⁻ q, F q ∂((Q.map f).prod (Q.map η)) := by rw [hind]
    _ = ∫⁻ x, ∫⁻ s, F (x, s) ∂(Q.map η) ∂(Q.map f) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ s, F (f ω, s) ∂(Q.map η) ∂Q := lintegral_map hF.lintegral_prod_right' hf

lemma pdf_mul (lam α : ℝ) (hlam : 0 < lam) (s y : ℝ) (hs : 0 ≤ s) :
    exponentialPDF lam s * ENNReal.ofReal (Real.exp (-α * s + y)) =
      ENNReal.ofReal lam * ENNReal.ofReal (Real.exp (-(α + lam) * s + y)) := by
  rw [exponentialPDF_of_nonneg hs, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hlam.le]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma tail_eq (lam t0 : ℝ) (hlam : 0 < lam) (ht0 : 0 ≤ t0) :
    ∫⁻ s in Set.Ici t0, exponentialPDF lam s = ENNReal.ofReal (Real.exp (-(lam * t0))) := by
  have h1 := lintegral_add_compl (μ := volume) (fun s => exponentialPDF lam s) (measurableSet_Ici (a := t0))
  rw [Set.compl_Ici, lintegral_exponentialPDF_eq_one hlam] at h1
  have h2 : ∫⁻ s in Set.Iio t0, exponentialPDF lam s =
      ENNReal.ofReal (1 - Real.exp (-(lam * t0))) := by
    rw [setLIntegral_congr Iio_ae_eq_Iic, lintegral_exponentialPDF_eq_antiDeriv hlam, if_pos ht0]
  rw [h2] at h1
  have hle : Real.exp (-(lam * t0)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam.le ht0))
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 hle)]
  congr 1
  ring

lemma runIntegral_top {Ω : Type*} (a : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (h : τ ω = ⊤) :
    runIntegral a Y τ ω = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t + Y t.toNNReal ω)) := by
  unfold runIntegral
  congr 2
  ext t
  rw [h]
  exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, le_top⟩⟩

lemma runIntegral_coe {Ω : Type*} (a : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (T : ℝ≥0) (h : τ ω = (T : WithTop ℝ≥0)) :
    runIntegral a Y τ ω = ∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-a * t + Y t.toNNReal ω)) := by
  unfold runIntegral
  congr 2
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_Ioc, h, WithTop.coe_le_coe]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, Real.toNNReal_le_iff_le_coe.1 h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, Real.toNNReal_le_iff_le_coe.2 h1⟩

lemma inner_eq {Ω : Type*} (α lam : ℝ) (hlam : 0 < lam) (Y : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (hrc : ∀ t, ContinuousWithinAt (fun t => Y t ω) (Set.Ici t) t) :
    ∫⁻ s, Fint α Y τ (ω, s) ∂(expMeasure lam) =
      payoffAt (α + lam) Y τ ω + ENNReal.ofReal lam * runIntegral (α + lam) Y τ ω := by
  set E : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(α + lam) * s + Y s.toNNReal ω)) with hEdef
  have hE : Measurable E := by
    have hm := PathCR.measurable_of_rightCont _ hrc
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_const.mul measurable_id).add hm))
  have hpdf : Measurable (exponentialPDF lam) :=
    (measurable_exponentialPDFReal lam).ennreal_ofReal
  rw [show expMeasure lam = volume.withDensity (exponentialPDF lam) from rfl,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hpdf
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  cases h : τ ω with
  | top =>
    have hpt : ∀ s, (exponentialPDF lam * fun s => Fint α Y τ (ω, s)) s =
        (Set.Ici 0).indicator (fun s => ENNReal.ofReal lam * E s) s := by
      intro s
      simp only [Pi.mul_apply]
      by_cases hs : s < 0
      · rw [exponentialPDF_of_neg hs, zero_mul, Set.indicator_of_notMem (by simpa using hs)]
      · replace hs := not_lt.1 hs
        rw [Set.indicator_of_mem (show s ∈ Set.Ici 0 from hs)]
        simp only [Fint, h]
        rw [show Shared.stopAt s.toNNReal ⊤ = s.toNNReal from rfl, Real.coe_toNNReal _ hs]
        exact pdf_mul lam α hlam s _ hs
    rw [lintegral_congr hpt, lintegral_indicator measurableSet_Ici, lintegral_const_mul _ hE,
      runIntegral_top _ _ _ _ h, setLIntegral_congr Ioi_ae_eq_Ici.symm]
    have hp : payoffAt (α + lam) Y τ ω = 0 := by
      unfold payoffAt; rw [h]
    rw [hp, zero_add]
  | coe T0 =>
    have hC := AV2.payoffAt_some (α + lam) Y τ ω T0 h
    set t0 : ℝ := (T0 : ℝ) with ht0
    set C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-α * t0 + Y T0 ω)) with hCdef
    have hpt : ∀ s, (exponentialPDF lam * fun s => Fint α Y τ (ω, s)) s =
        (Set.Ico 0 t0).indicator (fun s => ENNReal.ofReal lam * E s) s +
          (Set.Ici t0).indicator (fun s => exponentialPDF lam s * C) s := by
      intro s
      simp only [Pi.mul_apply]
      by_cases hs : s < 0
      · rw [exponentialPDF_of_neg hs, zero_mul,
          Set.indicator_of_notMem (show s ∉ Set.Ico 0 t0 from fun hm => absurd hm.1 (not_le.2 hs)),
          Set.indicator_of_notMem (show s ∉ Set.Ici t0 from fun hm =>
            absurd (le_trans T0.coe_nonneg hm) (not_le.2 hs)), add_zero]
      · replace hs := not_lt.1 hs
        simp only [Fint, h]
        rw [show Shared.stopAt s.toNNReal (T0 : WithTop ℝ≥0) = min s.toNNReal T0 from rfl]
        by_cases hst : s < t0
        · have hmin : min s.toNNReal T0 = s.toNNReal :=
            min_eq_left (Real.toNNReal_le_iff_le_coe.2 hst.le)
          rw [hmin, Real.coe_toNNReal _ hs, Set.indicator_of_mem (show s ∈ Set.Ico 0 t0 from ⟨hs, hst⟩),
            Set.indicator_of_notMem (show s ∉ Set.Ici t0 from fun hm => absurd hm (not_le.2 hst)),
            add_zero]
          exact pdf_mul lam α hlam s _ hs
        · replace hst := not_lt.1 hst
          have hmin : min s.toNNReal T0 = T0 :=
            min_eq_right (Real.le_toNNReal_iff_coe_le hs |>.2 hst)
          rw [hmin, Set.indicator_of_notMem (show s ∉ Set.Ico 0 t0 from fun hm => absurd hm.2 (not_lt.2 hst)),
            Set.indicator_of_mem (show s ∈ Set.Ici t0 from hst), zero_add]
    rw [lintegral_congr hpt, lintegral_add_left ((hE.const_mul (ENNReal.ofReal lam)).indicator measurableSet_Ico),
      lintegral_indicator measurableSet_Ico, lintegral_indicator measurableSet_Ici,
      lintegral_const_mul _ hE, lintegral_mul_const _ hpdf, tail_eq lam t0 hlam T0.coe_nonneg,
      runIntegral_coe _ _ _ _ T0 h, setLIntegral_congr Ico_ae_eq_Ioc, hC]
    have hBC : ENNReal.ofReal (Real.exp (-(lam * t0))) * C =
        ENNReal.ofReal (Real.exp (-(α + lam) * t0 + Y T0 ω)) := by
      rw [hCdef, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [hBC]
    exact add_comm _ _

end Avram2004.Canadized.ETA

open MeasureTheory ProbabilityTheory Filter Topology NNReal ENNReal Avram2004 Avram2004.Canadized in
theorem eta_core {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℝ≥0 → Ω → ℝ)
    (hX : Shared.IsSNLevyWrt 𝓕 P X) (hS : Shared.Standing P X) (r : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r)
    (hQ : Shared.IsEsscher 𝓕 P Q X r) (α : ℝ) (hα : 0 < α) (η : Ω → ℝ) (lam : ℝ)
    (hη : IsExpClock 𝓕 Q η lam) (p : ℝ) (hp : p = α + lam + r)
    (τ : Ω → WithTop ℝ≥0) (hτ : τ ∈ Admissible 𝓕 Q) (z : ℝ) (hz : 0 ≤ z) :
    ∫⁻ ω, crPayoff α z X η τ ω ∂Q =
      ∫⁻ ω, (payoffAt (α + lam) (Shared.refl 0 (-z) X) τ ω
        + ENNReal.ofReal lam * runIntegral (α + lam) (Shared.refl 0 (-z) X) τ ω) ∂Q := by
  obtain ⟨hlam, hηm, hlaw, hind⟩ := hη
  have hrc : ∀ ω t, ContinuousWithinAt (fun t => Shared.refl 0 (-z) X t ω) (Set.Ici t) t :=
    fun ω t => AV2.refl_rc hX.isSNLevy 0 (-z) ω t
  have hle : (⨆ t, 𝓕 t) ≤ m := iSup_le fun t => 𝓕.le t
  have hYm : ∀ t, Measurable[⨆ t, 𝓕 t] (Shared.refl 0 (-z) X t) := fun t =>
    (AV1.measurable_refl 𝓕 P X hX 0 (-z) t).mono (le_iSup (fun t => 𝓕 t) t) le_rfl
  have hτm : ∀ c : ℝ≥0, MeasurableSet[⨆ t, 𝓕 t] {ω | τ ω ≤ c} := fun c =>
    le_iSup (fun t => 𝓕 t) c _ (hτ.1 c)
  have hFm := @ETA.measurable_Fint Ω (⨆ t, 𝓕 t) α (Shared.refl 0 (-z) X) hYm hrc τ hτm
  have hIF : @IndepFun Ω Ω ℝ m (⨆ t, 𝓕 t) _ id η Q := by
    have h : Indep (MeasurableSpace.comap id (⨆ t, 𝓕 t))
        (MeasurableSpace.comap η (inferInstance : MeasurableSpace ℝ)) Q := by
      rw [MeasurableSpace.comap_id]
      exact hind.symm
    exact h
  have key := @ETA.indep_fubini Ω Ω m (⨆ t, 𝓕 t) Q _ id η (measurable_id'' hle) hηm hIF
    (ETA.Fint α (Shared.refl 0 (-z) X) τ) hFm
  calc ∫⁻ ω, crPayoff α z X η τ ω ∂Q
      = ∫⁻ ω, ETA.Fint α (Shared.refl 0 (-z) X) τ (ω, η ω) ∂Q :=
        lintegral_congr fun ω => ETA.crPayoff_eq α z X η τ ω
    _ = ∫⁻ ω, ∫⁻ s, ETA.Fint α (Shared.refl 0 (-z) X) τ (ω, s) ∂(Q.map η) ∂Q := key
    _ = _ := by
        rw [hlaw]
        exact lintegral_congr fun ω => ETA.inner_eq α lam hlam _ τ ω (hrc ω)

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Avram2004.Markov92562e40

theorem sm_freeze {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]
    (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (τ : Ω → ℝ≥0) (hτ : Measurable τ) {A : Set Ω} (hAm : MeasurableSet A)
    {V : Ω → E} (hV : Measurable V)
    (hAV : ∀ S : Set E, MeasurableSet S → ∀ t : ℝ≥0,
      MeasurableSet[𝓕 t] (A ∩ V ⁻¹' S ∩ {ω | τ ω ≤ t}))
    {F : E × (ℝ≥0 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in A, F (V ω, postPath X (τ ω) ω) ∂P =
      ∫⁻ ω in A, ∫⁻ ω', F (V ω, fun u => X u ω') ∂P ∂P := by
  have hXL := hX.isSNLevy
  have hXm := hXL.measurable
  have hZ : Measurable (fun ω => postPath X (τ ω) ω) := measurable_post hXL τ hτ
  have hpath : Measurable (fun ω (u : ℝ≥0) => X u ω) := measurable_pi_lambda _ fun u => hXm u
  have hpair : Measurable (fun ω => (V ω, postPath X (τ ω) ω)) := hV.prodMk hZ
  have hmap : (P.restrict A).map (fun ω => (V ω, postPath X (τ ω) ω)) =
      ((P.restrict A).map V).prod (P.map (fun ω (u : ℝ≥0) => X u ω)) := by
    symm
    refine Measure.prod_eq fun s B hs hB => ?_
    rw [Measure.map_apply hpair (hs.prod hB), Measure.map_apply hV hs,
      Measure.map_apply hpath hB, Measure.restrict_apply (hpair (hs.prod hB)),
      Measure.restrict_apply (hV hs)]
    have h := strongMarkov_set 𝓕 P X hX τ hτ (A ∩ V ⁻¹' s) (hAm.inter (hV hs))
      (hAV s hs) B hB
    have e1 : (fun ω => (V ω, postPath X (τ ω) ω)) ⁻¹' s ×ˢ B ∩ A =
        A ∩ V ⁻¹' s ∩ {ω | (fun u => X (τ ω + u) ω - X (τ ω) ω) ∈ B} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
      unfold postPath
      tauto
    rw [e1, h, Set.inter_comm]
    rfl
  calc ∫⁻ ω in A, F (V ω, postPath X (τ ω) ω) ∂P
      = ∫⁻ z, F z ∂((P.restrict A).map (fun ω => (V ω, postPath X (τ ω) ω))) :=
        (lintegral_map hF hpair).symm
    _ = ∫⁻ z, F z ∂(((P.restrict A).map V).prod (P.map (fun ω (u : ℝ≥0) => X u ω))) := by
        rw [hmap]
    _ = ∫⁻ v, ∫⁻ w, F (v, w) ∂(P.map (fun ω (u : ℝ≥0) => X u ω)) ∂((P.restrict A).map V) :=
        lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω in A, ∫⁻ w, F (V ω, w) ∂(P.map (fun ω (u : ℝ≥0) => X u ω)) ∂P :=
        lintegral_map hF.lintegral_prod_right' hV
    _ = ∫⁻ ω in A, ∫⁻ ω', F (V ω, fun u => X u ω') ∂P ∂P := by
        refine lintegral_congr fun ω => ?_
        exact lintegral_map (hF.comp (measurable_const.prodMk measurable_id)) hpath

lemma sm_measurable_stopAt {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω => Shared.stopAt t (τ ω)) := by
  refine @measurable_of_Iic _ _ _ _ _ (𝓕 t) _ _ _ _ fun c => ?_
  by_cases htc : t ≤ c
  · have : (fun ω => Shared.stopAt t (τ ω)) ⁻¹' Set.Iic c = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact (Canadized.AV2.stopAt_le t (τ ω)).trans htc
    rw [this]; exact @MeasurableSet.univ _ (𝓕 t)
  · push Not at htc
    have : (fun ω => Shared.stopAt t (τ ω)) ⁻¹' Set.Iic c = {ω | τ ω ≤ (c : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      cases hτω : τ ω with
      | top =>
        simp only [Shared.stopAt]
        constructor
        · intro h; exact absurd h (not_le.2 htc)
        · intro h; exact absurd h (not_le.2 (WithTop.coe_lt_top c))
      | coe r =>
        simp only [Shared.stopAt, WithTop.coe_le_coe, min_le_iff]
        constructor
        · rintro (h | h)
          · exact absurd h (not_le.2 htc)
          · exact h
        · intro h; exact Or.inr h
    rw [this]
    exact 𝓕.mono htc.le _ (hτ c)

lemma sm_measurable_refl_stopAt {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (y : ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω => Shared.refl y 0 X (Shared.stopAt t (τ ω)) ω) := by
  have hXL := hX.isSNLevy
  set σ : Ω → ℝ≥0 := fun ω => Shared.stopAt t (τ ω) with hσdef
  have hσ : Measurable[𝓕 t] σ := sm_measurable_stopAt 𝓕 τ hτ t
  have hσt : ∀ ω, σ ω ≤ t := fun ω => Canadized.AV2.stopAt_le t (τ ω)

  let g : ℕ → ℝ≥0 → ℝ≥0 := fun n s => min (Canadized.AV2.grid n ⌈s * 2 ^ n⌉₊) t
  have hmeas : ∀ n, Measurable[𝓕 t] (fun ω => Shared.refl y 0 X (g n (σ ω)) ω) := by
    intro n
    have hk : Measurable[𝓕 t] (fun ω => ⌈σ ω * 2 ^ n⌉₊) :=
      Nat.measurable_ceil.comp (hσ.mul_const _)
    have hH : ∀ j : ℕ, Measurable[𝓕 t]
        (fun ω => Shared.refl y 0 X (min (Canadized.AV2.grid n j) t) ω) := fun j =>
      (measurable_refl_past 𝓕 P X hX y _).mono (𝓕.mono (min_le_right _ _)) le_rfl
    intro S hS
    have : (fun ω => Shared.refl y 0 X (g n (σ ω)) ω) ⁻¹' S =
        ⋃ j : ℕ, (fun ω => ⌈σ ω * 2 ^ n⌉₊) ⁻¹' {j} ∩
          (fun ω => Shared.refl y 0 X (min (Canadized.AV2.grid n j) t) ω) ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, g]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨j, hj, h⟩; rw [hj]; exact h
    rw [this]
    exact MeasurableSet.iUnion fun j => (hk (measurableSet_singleton j)).inter (hH j hS)
  have hlim : ∀ ω, Tendsto (fun n => Shared.refl y 0 X (g n (σ ω)) ω) atTop
      (𝓝 (Shared.refl y 0 X (σ ω) ω)) := by
    intro ω
    have h1 := Canadized.AV2.grid_tendsto (σ ω)
    have h2 : Tendsto (fun n => g n (σ ω)) atTop (𝓝[≥] (σ ω)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have h3 : Tendsto (fun n => min (Canadized.AV2.grid n ⌈σ ω * 2 ^ n⌉₊) t) atTop
            (𝓝 (min (σ ω) t)) :=
          (tendsto_nhds_of_tendsto_nhdsWithin h1).min tendsto_const_nhds
        rw [min_eq_left (hσt ω)] at h3
        exact h3
      · exact le_min (Canadized.AV2.grid_ceil_ge n (σ ω)) (hσt ω)
    exact (reflY_rc hXL y ω (σ ω)).tendsto.comp h2
  let _ : MeasurableSpace Ω := 𝓕 t
  exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 hlim)

noncomputable def finT {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 := WithTop.untopD 0 (τ ω)

lemma measurable_finT {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) : Measurable (finT τ) := by
  have hle : ∀ c : ℝ≥0, MeasurableSet {ω | τ ω ≤ (c : WithTop ℝ≥0)} := fun c => 𝓕.le c _ (hτ c)
  have htop : MeasurableSet {ω | τ ω = ⊤} := by
    have : {ω | τ ω = ⊤} = ⋂ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_le]
      constructor
      · intro h n; rw [h]; exact WithTop.coe_lt_top _
      · intro h
        by_contra hne
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
        obtain ⟨n, hn⟩ := exists_nat_ge r
        have := h n
        rw [← hr] at this
        exact absurd (WithTop.coe_lt_coe.1 this) (not_lt.2 hn)
    rw [this]
    exact MeasurableSet.iInter fun n => (hle n).compl
  refine measurable_of_Iic fun c => ?_
  have : finT τ ⁻¹' Set.Iic c = {ω | τ ω ≤ (c : WithTop ℝ≥0)} ∪ {ω | τ ω = ⊤} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq, finT]
    cases τ ω with
    | top => simp [WithTop.untopD_top]
    | coe r =>
      rw [show WithTop.untopD 0 (r : WithTop ℝ≥0) = r from rfl]
      exact ⟨fun h => Or.inl (WithTop.coe_le_coe.2 h),
        fun h => h.elim WithTop.coe_le_coe.1 (fun h' => absurd h' WithTop.coe_ne_top)⟩
  rw [this]
  exact (hle c).union htop

lemma sm_hAV {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (y : ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) :
    ∀ S : Set (ℝ≥0 × ℝ), MeasurableSet S → ∀ t : ℝ≥0,
      MeasurableSet[𝓕 t] ({ω | τ ω ≠ ⊤} ∩
        (fun ω => (finT τ ω, Shared.refl y 0 X (finT τ ω) ω)) ⁻¹' S ∩ {ω | finT τ ω ≤ t}) := by
  intro S hS t
  have heq : {ω | τ ω ≠ ⊤} ∩
      (fun ω => (finT τ ω, Shared.refl y 0 X (finT τ ω) ω)) ⁻¹' S ∩ {ω | finT τ ω ≤ t} =
      {ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩
        (fun ω => (Shared.stopAt t (τ ω), Shared.refl y 0 X (Shared.stopAt t (τ ω)) ω)) ⁻¹' S := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, finT]
    cases τ ω with
    | top =>
      simp
      intro h; exact absurd h (not_le.2 (WithTop.coe_lt_top t))
    | coe r =>
      simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, WithTop.untopD_coe, true_and,
        WithTop.coe_le_coe, Shared.stopAt]
      constructor
      · rintro ⟨h1, h2⟩; rw [min_eq_right h2]; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; rw [min_eq_right h2] at h1; exact ⟨h1, h2⟩
  rw [heq]
  exact (hτ t).inter (((sm_measurable_stopAt 𝓕 τ hτ t).prodMk
    (sm_measurable_refl_stopAt 𝓕 P X hX y τ hτ t)) hS)

set_option maxHeartbeats 1000000 in

theorem sm_resolvent {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (β y : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, (∫⁻ s in Set.Ioi (finT τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(β * s))) * f (Shared.refl y 0 X (Real.toNNReal s) ω)) ∂P =
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (Real.exp (-(β * (finT τ ω : ℝ)))) *
        resU P X β f (Shared.refl y 0 X (finT τ ω) ω) ∂P := by
  have hXL := hX.isSNLevy
  set A : Set Ω := {ω | τ ω ≠ ⊤} with hAdef
  set T := finT τ with hTdef
  have hT : Measurable T := measurable_finT 𝓕 τ hτ
  have hTr : Measurable (fun ω => (T ω : ℝ)) := measurable_coe_nnreal_real.comp hT
  have hAm : MeasurableSet A := by
    have : A = (⋂ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}ᶜ)ᶜ := by
      ext ω
      simp only [hAdef, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, not_forall, not_not]
      constructor
      · intro hne
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
        obtain ⟨n, hn⟩ := exists_nat_ge r
        exact ⟨n, by rw [← hr]; exact WithTop.coe_le_coe.2 hn⟩
      · rintro ⟨n, hn⟩ h; rw [h] at hn; exact absurd hn (by simp)
    rw [this]
    exact (MeasurableSet.iInter fun n => (𝓕.le _ _ (hτ _)).compl).compl
  have hYT : Measurable (fun ω => Shared.refl y 0 X (T ω) ω) := by
    have h := (measurable_reflY hXL).comp
      ((measurable_const : Measurable (fun _ : Ω => y)).prodMk (hTr.prodMk measurable_id))
    convert h using 1
    funext ω
    simp only [Function.comp, Real.toNNReal_coe, id]
  have hV : Measurable (fun ω => (T ω, Shared.refl y 0 X (T ω) ω)) := hT.prodMk hYT
  have hc : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-(β * r)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  have hJ : Measurable (fun p : ℝ × Ω => f (Shared.refl y 0 X (Real.toNNReal p.1) p.2)) :=
    (hf.comp (measurable_reflY hXL)).comp (measurable_const.prodMk measurable_id)
  have hK := measurable_resK (P := P) hXL hf
  have hct : ∀ r a : ℝ, ENNReal.ofReal (Real.exp (-(β * (r + a)))) =
      ENNReal.ofReal (Real.exp (-(β * a))) * ENNReal.ofReal (Real.exp (-(β * r))) := by
    intro r a
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(β * (r + T ω)))) *
          f (Shared.refl y 0 X (Real.toNNReal (r + T ω)) ω) ∂P =
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(β * (r + T ω)))) *
          ∫⁻ ω', f (Shared.refl (Shared.refl y 0 X (T ω) ω) 0 X (Real.toNNReal r) ω') ∂P ∂P := by
    intro r hr
    have hr' : 0 < r := hr
    have hG : Measurable (fun z : (ℝ≥0 × ℝ) × (ℝ≥0 → ℝ) =>
        ENNReal.ofReal (Real.exp (-(β * (r + (z.1.1 : ℝ))))) *
          f (reflQ (Real.toNNReal r) (z.1.2, z.2))) := by
      refine (hc.comp (measurable_const.add
        (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_fst)))).mul ?_
      exact (hf.comp (measurable_reflQ _)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(β * (r + T ω)))) *
          f (Shared.refl y 0 X (Real.toNNReal (r + T ω)) ω) ∂P
        = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(β * (r + ((T ω, Shared.refl y 0 X (T ω) ω).1 : ℝ))))) *
            f (reflQ (Real.toNNReal r) ((T ω, Shared.refl y 0 X (T ω) ω).2,
              postPath X (T ω) ω)) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [refl_post_eq hXL y (T ω) hr' ω]
      _ = ∫⁻ ω in A, ∫⁻ ω', ENNReal.ofReal (Real.exp (-(β * (r + ((T ω, Shared.refl y 0 X (T ω) ω).1 : ℝ))))) *
            f (reflQ (Real.toNNReal r) ((T ω, Shared.refl y 0 X (T ω) ω).2,
              fun u => X u ω')) ∂P ∂P :=
          sm_freeze 𝓕 P X hX T hT hAm hV (sm_hAV 𝓕 P X hX y τ hτ) hG
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun ω' => ?_
          rw [refl_eq_reflQ X _ _ ω' (hXL.right_continuous ω') (supP_bdd hXL _ ω')]
  calc ∫⁻ ω in A, (∫⁻ s in Set.Ioi (T ω : ℝ), ENNReal.ofReal (Real.exp (-(β * s))) *
        f (Shared.refl y 0 X (Real.toNNReal s) ω)) ∂P
      = ∫⁻ ω in A, (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(β * (r + T ω)))) *
          f (Shared.refl y 0 X (Real.toNNReal (r + T ω)) ω)) ∂P := by
        refine lintegral_congr fun ω => ?_
        exact setLIntegral_Ioi_shift
          (fun s => ENNReal.ofReal (Real.exp (-(β * s))) *
            f (Shared.refl y 0 X (Real.toNNReal s) ω)) (T ω)
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(β * (r + T ω)))) *
          f (Shared.refl y 0 X (Real.toNNReal (r + T ω)) ω) ∂P := by
        refine lintegral_lintegral_swap ?_
        exact ((hc.comp (measurable_snd.add (hTr.comp measurable_fst))).mul
          (hJ.comp ((measurable_snd.add (hTr.comp measurable_fst)).prodMk
            measurable_fst))).aemeasurable
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(β * (r + T ω)))) *
          ∫⁻ ω', f (Shared.refl (Shared.refl y 0 X (T ω) ω) 0 X (Real.toNNReal r) ω') ∂P ∂P :=
        setLIntegral_congr_fun measurableSet_Ioi fun r hr => hinner r hr
    _ = ∫⁻ ω in A, (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(β * (r + T ω)))) *
          ∫⁻ ω', f (Shared.refl (Shared.refl y 0 X (T ω) ω) 0 X (Real.toNNReal r) ω') ∂P) ∂P := by
        refine lintegral_lintegral_swap ?_
        exact ((hc.comp (measurable_fst.add (hTr.comp measurable_snd))).mul
          (hK.comp ((hYT.comp measurable_snd).prodMk measurable_fst))).aemeasurable
    _ = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(β * (T ω : ℝ)))) *
          resU P X β f (Shared.refl y 0 X (T ω) ω) ∂P := by
        refine lintegral_congr fun ω => ?_
        simp_rw [hct, mul_assoc]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl

end Avram2004.Markov92562e40


