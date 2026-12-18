-- Prove2me | solution 1 for FourierRankQLB.corollary_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:23:26.941422+00:00
-- url     : https://prove2.me/submissions/310459b5-f44e-4901-961a-2d6fcbe72b66

import Mathlib
import Definitions.hex_3a.hex_2a.Def_FourierRankQLB_thresholdOracle
import Definitions.hex_44.hex_5d.Def_FourierRankQLB_phase
import Definitions.hex_f3.hex_53.Def_FourierRankQLB_QueryAlg_outcomeProb
import Definitions.hex_fe.hex_ff.Def_FourierRankQLB_boolSign
import Theorems.hex_13.hex_8d.Thm_FourierRankQLB_theorem_3_3
import Theorems.hex_6e.hex_06.Thm_FourierRankQLB_lemma_3_4

open MeasureTheory Filter Matrix Finset
open scoped Topology

open FourierRankQLB

namespace StepApprox

/-- the clipped ramp, `-1` on `(-∞,0]`, `1` on `[1/(k+1), ∞)` -/
noncomputable def ramp (k : ℕ) (u : ℝ) : ℝ := max (-1) (min 1 (2 * ((k : ℝ) + 1) * u - 1))

lemma ramp_continuous (k : ℕ) : Continuous (ramp k) := by
  unfold ramp; fun_prop

lemma abs_ramp_le (k : ℕ) (u : ℝ) : |ramp k u| ≤ 1 := by
  unfold ramp; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- a trigonometric polynomial with frequencies `ω j`, `|j| ≤ N` -/
noncomputable def trig (N : ℕ) (c : ℤ → ℂ) (ω : ℝ) (u : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(N : ℤ)) N, c j * Complex.exp (Complex.I * ((ω * j : ℝ) : ℂ) * (u : ℂ))

lemma trig_continuous (N : ℕ) (c : ℤ → ℂ) (ω : ℝ) : Continuous (trig N c ω) := by
  unfold trig; fun_prop

lemma trig_extend {N M : ℕ} (hNM : N ≤ M) {c : ℤ → ℂ} (hc : ∀ j, j ∉ Icc (-(N : ℤ)) N → c j = 0)
    (ω u : ℝ) : trig M c ω u = trig N c ω u := by
  unfold trig
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    constructor <;> omega
  · intro j _ hj
    rw [hc j hj, zero_mul]

lemma base (k : ℕ) : ∃ (N : ℕ) (c : ℤ → ℂ), (∀ j, j ∉ Icc (-(N : ℤ)) N → c j = 0) ∧
    (∀ u, ‖trig N c (2 * Real.pi / (4 * ((k : ℝ) + 2))) u‖ ≤ 1) ∧
    ∀ u, |u| ≤ (k : ℝ) + 1 →
      ‖trig N c (2 * Real.pi / (4 * ((k : ℝ) + 2))) u - (ramp k u : ℂ)‖ ≤ 2 / ((k : ℝ) + 1) := by
  set T : ℝ := 4 * ((k : ℝ) + 2) with hT
  have hTpos : 0 < T := by positivity
  have : Fact (0 < T) := ⟨hTpos⟩
  set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
  have hεpos : 0 < ε := by positivity
  let g : C(AddCircle T, ℂ) :=
    ⟨fun y => ((ramp k (T / (2 * Real.pi) * Real.arcsin ((fourier 1 y).im)) : ℝ) : ℂ), by
      have h1 : Continuous fun y : AddCircle T => (fourier 1 y).im :=
        Complex.continuous_im.comp (fourier 1).continuous
      exact Complex.continuous_ofReal.comp ((ramp_continuous k).comp
        (continuous_const.mul (Real.continuous_arcsin.comp h1)))⟩
  have hg_norm : ∀ y, ‖g y‖ ≤ 1 := by
    intro y
    change ‖((ramp k _ : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_ramp_le _ _
  have hg_coe : ∀ u : ℝ, |u| ≤ (k : ℝ) + 1 → g (u : AddCircle T) = (ramp k u : ℂ) := by
    intro u hu
    change ((ramp k (T / (2 * Real.pi) * Real.arcsin ((fourier 1 (u : AddCircle T)).im)) : ℝ) : ℂ)
      = (ramp k u : ℂ)
    congr 2
    have him : (fourier 1 (u : AddCircle T)).im = Real.sin (2 * Real.pi * u / T) := by
      rw [fourier_coe_apply]
      have : (2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (u : ℂ) / (T : ℂ)) =
          ((2 * Real.pi * u / T : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im]
    rw [him]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hb : |2 * Real.pi * u / T| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      have : |u| ≤ T / 4 := by rw [hT]; linarith
      nlinarith
    rw [abs_le] at hb
    rw [Real.arcsin_sin hb.1 hb.2]
    field_simp
  -- approximate g by a trigonometric polynomial
  have hmem : g ∈ (Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
  obtain ⟨h, hh, hgh⟩ := Metric.mem_closure_iff.1 hmem ε hεpos
  obtain ⟨l, hl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (SetLike.mem_coe.1 hh)
  set N : ℕ := l.support.sup Int.natAbs with hN
  have hsupp : ∀ j, j ∉ Icc (-(N : ℤ)) N → l j = 0 := by
    intro j hj
    by_contra hne
    apply hj
    have : j.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 hne)
    simp only [Finset.mem_Icc]
    constructor <;> omega
  have hnorm1 : ‖(1 + (ε : ℂ))‖ = 1 + ε := by
    rw [show (1 + (ε : ℂ)) = ((1 + ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hne : (1 + (ε : ℂ)) ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [hnorm1, norm_zero] at this; linarith
  -- the polynomial equals `h / (1 + ε)` on the line
  have htrig : ∀ u : ℝ, trig N (fun j => l j / (1 + ε)) (2 * Real.pi / T) u
      = h (u : AddCircle T) / (1 + ε) := by
    intro u
    rw [← hl]
    simp only [trig, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    have hterm : ∀ j : ℤ, l j / (1 + (ε : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / T * j : ℝ) : ℂ) * (u : ℂ))
        = l j * (fourier j) (u : AddCircle T) / (1 + ε) := by
      intro j
      rw [fourier_coe_apply]
      have : Complex.I * ((2 * Real.pi / T * j : ℝ) : ℂ) * (u : ℂ)
          = 2 * ↑Real.pi * Complex.I * (j : ℂ) * u / T := by
        push_cast; ring
      rw [this]; ring
    simp_rw [hterm]
    symm
    apply Finset.sum_subset
    · intro j hj
      by_contra hj'
      exact (Finsupp.mem_support_iff.1 hj) (hsupp j hj')
    · intro j _ hj
      rw [Finsupp.notMem_support_iff.1 hj]; simp
  have hh_norm : ∀ y, ‖h y‖ ≤ 1 + ε := by
    intro y
    have h1 : dist (g y) (h y) ≤ dist g h := ContinuousMap.dist_apply_le_dist y
    rw [dist_eq_norm] at h1
    have h2 : ‖h y‖ ≤ ‖g y‖ + ‖g y - h y‖ := by
      calc ‖h y‖ = ‖g y - (g y - h y)‖ := by congr 1; abel
        _ ≤ ‖g y‖ + ‖g y - h y‖ := norm_sub_le _ _
    linarith [hg_norm y]
  refine ⟨N, fun j => l j / (1 + ε), ?_, ?_, ?_⟩
  · intro j hj
    show l j / (1 + (ε : ℂ)) = 0
    rw [hsupp j hj, zero_div]
  · intro u
    rw [htrig u, norm_div, hnorm1, div_le_one (by linarith)]
    exact hh_norm _
  · intro u hu
    rw [htrig u, ← hg_coe u hu]
    have hd : ‖h (u : AddCircle T) - g u‖ < ε := by
      rw [← dist_eq_norm, dist_comm]; exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hgh
    have hgn := hg_norm (u : AddCircle T)
    have key : h (u : AddCircle T) / (1 + ε) - g u = ((h u - g u) - (ε : ℂ) * g u) / (1 + ε) := by
      field_simp
      ring
    rw [key, norm_div, hnorm1, div_le_iff₀ (by linarith)]
    have h3 : ‖h (u : AddCircle T) - g u - (ε : ℂ) * g u‖ ≤ ‖h (u : AddCircle T) - g u‖ + ε * ‖g u‖ := by
      calc _ ≤ ‖h (u : AddCircle T) - g u‖ + ‖(ε : ℂ) * g u‖ := norm_sub_le _ _
        _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεpos]
    have h4 : 2 / ((k : ℝ) + 1) = 2 * ε := by rw [hε]; ring
    rw [h4]
    nlinarith


theorem universal : ∃ (c : ℕ → ℤ → ℂ) (ω : ℕ → ℝ),
    (∀ a u, ‖trig a (c a) (ω a) u‖ ≤ 1) ∧
    ∀ u, Tendsto (fun a => trig a (c a) (ω a) u) atTop (𝓝 (if u ≤ 0 then (-1 : ℂ) else 1)) := by
  choose N c hc hb ha using base
  set ω₀ : ℕ → ℝ := fun k => 2 * Real.pi / (4 * ((k : ℝ) + 2)) with hω₀
  have hconv : ∀ u, Tendsto (fun k => trig (N k) (c k) (ω₀ k) u) atTop
      (𝓝 (if u ≤ 0 then (-1 : ℂ) else 1)) := by
    intro u
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨K, hK⟩ := exists_nat_gt (max |u| (if u ≤ 0 then 0 else 1 / u))
    have hev : ∀ᶠ k in atTop, ‖trig (N k) (c k) (ω₀ k) u - (if u ≤ 0 then (-1 : ℂ) else 1)‖
        ≤ 2 / ((k : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop K] with k hk
      have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
      have hu : |u| ≤ (k : ℝ) + 1 := by
        have := le_max_left |u| (if u ≤ 0 then 0 else 1 / u); linarith
      have hramp : (ramp k u : ℂ) = (if u ≤ 0 then (-1 : ℂ) else 1) := by
        split_ifs with h0
        · have : ramp k u = -1 := by
            unfold ramp
            have : 2 * ((k : ℝ) + 1) * u - 1 ≤ -1 := by
              nlinarith [(by positivity : (0 : ℝ) ≤ k)]
            rw [max_eq_left]; exact le_trans (min_le_right _ _) this
          rw [this]; push_cast; ring
        · have hpos : 0 < u := lt_of_not_ge h0
          have : ramp k u = 1 := by
            unfold ramp
            have h1u : 1 / u < K := by
              have := lt_of_le_of_lt (le_max_right _ _) hK
              rw [if_neg h0] at this; exact this
            have : 1 ≤ 2 * ((k : ℝ) + 1) * u - 1 := by
              rw [div_lt_iff₀ hpos] at h1u
              nlinarith
            rw [min_eq_left this, max_eq_right (by norm_num)]
          rw [this]; push_cast; ring
      rw [← hramp]
      exact ha k u hu
    have h0 : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      ring
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev h0
  let κ : ℕ → ℕ := fun a => Nat.findGreatest (fun k => N k ≤ a) a
  have hκ : Tendsto κ atTop atTop := by
    rw [tendsto_atTop]
    intro K
    rw [eventually_atTop]
    exact ⟨max K (N K), fun a ha =>
      Nat.le_findGreatest (le_of_max_le_left ha) (le_of_max_le_right ha)⟩
  have hκN : ∀ a, N 0 ≤ a → N (κ a) ≤ a := fun a ha =>
    Nat.findGreatest_spec (P := fun k => N k ≤ a) (Nat.zero_le a) ha
  refine ⟨fun a => if N (κ a) ≤ a then c (κ a) else 0, fun a => ω₀ (κ a), ?_, ?_⟩
  · intro a u
    by_cases h : N (κ a) ≤ a
    · simp only [h, if_true]
      rw [trig_extend h (hc (κ a))]
      exact hb _ u
    · simp only [h, if_false]
      simp [trig]
  · intro u
    refine Tendsto.congr' ?_ ((hconv u).comp hκ)
    filter_upwards [eventually_ge_atTop (N 0)] with a ha
    have h := hκN a ha
    simp only [Function.comp_apply, h, if_true]
    rw [trig_extend h (hc (κ a))]

end StepApprox

namespace C45Aux

section General

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

lemma memLp_smul_bdd (g : α → ℂ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (Ψ : Lp K 2 μ) : MemLp (fun x => g x • Ψ x) 2 μ := by
  refine (Lp.memLp Ψ).of_le (hg.aestronglyMeasurable.smul (Lp.aestronglyMeasurable Ψ)) ?_
  refine ae_of_all _ fun x => ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hgb x)

/-- multiplication by a measurable scalar function bounded by one -/
noncomputable def mulLp (g : α → ℂ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1) :
    Lp K 2 μ →L[ℂ] Lp K 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun Ψ => (memLp_smul_bdd g hg hgb Ψ).toLp _
      map_add' := fun Ψ Φ => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb (Ψ + Φ)),
          Lp.coeFn_add ((memLp_smul_bdd g hg hgb Ψ).toLp _) ((memLp_smul_bdd g hg hgb Φ).toLp _),
          MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb Ψ), MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb Φ),
          Lp.coeFn_add Ψ Φ] with Q h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [h5, Pi.add_apply, smul_add]
      map_smul' := fun c Ψ => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb (c • Ψ)),
          Lp.coeFn_smul c ((memLp_smul_bdd g hg hgb Ψ).toLp _),
          MemLp.coeFn_toLp (memLp_smul_bdd g hg hgb Ψ), Lp.coeFn_smul c Ψ] with Q h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        simp only [h4, Pi.smul_apply]
        rw [smul_comm] }
    1 (fun Ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Lp.norm_toLp, Lp.norm_def]
      apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top Ψ)
      apply eLpNorm_mono
      intro Q
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hgb Q))

lemma coeFn_mulLp (g : α → ℂ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (Ψ : Lp K 2 μ) : (mulLp g hg hgb Ψ : α → K) =ᵐ[μ] fun x => g x • Ψ x := by
  unfold mulLp
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

lemma Lp_coeFn_sum {E : Type*} [NormedAddCommGroup E]
    {p : ENNReal} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, Pi.add_apply, h2]

/-- dominated convergence for multipliers bounded by one -/
lemma tendsto_eLpNorm_mul (p : ℕ → α → ℂ) (hp : ∀ a, Measurable (p a)) (hpb : ∀ a x, ‖p a x‖ ≤ 1)
    (φ : α → ℂ) (hφ : Measurable φ) (hφb : ∀ x, ‖φ x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun a => p a x) atTop (𝓝 (φ x))) (Ψ : Lp K 2 μ) :
    Tendsto (fun a => eLpNorm (fun x => (p a x - φ x) • Ψ x) 2 μ) atTop (𝓝 0) := by
  have hΨm : MemLp (fun x => Ψ x) 2 μ := Lp.memLp Ψ
  have hfin : ∫⁻ x, ‖Ψ x‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    have := hΨm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at this
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2] at this
    intro htop
    rw [htop] at this
    simp at this
  have hF : Tendsto (fun a => ∫⁻ x, ‖(p a x - φ x) • Ψ x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun a x => ‖(p a x - φ x) • Ψ x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun x => (2 : ENNReal) ^ (2 : ℝ) * ‖Ψ x‖ₑ ^ (2 : ℝ)) ?_ ?_ ?_ ?_
    · simpa using this
    · intro a
      have : AEStronglyMeasurable (fun x => (p a x - φ x) • Ψ x) μ :=
        (((hp a).sub hφ).aestronglyMeasurable).smul (Lp.aestronglyMeasurable Ψ)
      exact (this.enorm.pow_const _)
    · intro a
      refine ae_of_all _ fun x => ?_
      simp only
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [enorm_smul]
      gcongr
      calc ‖p a x - φ x‖ₑ ≤ ‖p a x‖ₑ + ‖φ x‖ₑ := enorm_sub_le
        _ ≤ 1 + 1 := by
          gcongr
          · rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hpb a x)
          · rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hφb x)
        _ = 2 := by norm_num
    · rw [lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_ne_top (by simp) hfin
    · filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun a => (p a x - φ x) • Ψ x) atTop (𝓝 ((φ x - φ x) • Ψ x)) :=
        ((hx.sub tendsto_const_nhds).smul tendsto_const_nhds)
      rw [sub_self, zero_smul] at h1
      have h2 := (continuous_enorm.tendsto 0).comp h1
      rw [enorm_zero] at h2
      have h3 := (ENNReal.continuous_rpow_const (y := 2)).tendsto 0 |>.comp h2
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      exact h3
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num), h2]
  have h4 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp hF
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
  exact h4

end General

/-- dominated convergence in `L²` for vector-valued functions -/
lemma tendsto_eLpNorm_dom {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*}
    [NormedAddCommGroup E] (F : ℕ → α → E) (f : α → E) (hF : ∀ k, AEStronglyMeasurable (F k) μ)
    (hf : AEStronglyMeasurable f μ) (b : α → ℝ) (hb : MemLp b 2 μ)
    (hFb : ∀ k, ∀ᵐ x ∂μ, ‖F k x - f x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    Tendsto (fun k => eLpNorm (fun x => F k x - f x) 2 μ) atTop (𝓝 0) := by
  have hfin : ∫⁻ x, ‖b x‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    have := hb.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at this
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2] at this
    intro htop
    rw [htop] at this
    simp at this
  have hF2 : Tendsto (fun k => ∫⁻ x, ‖F k x - f x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun k x => ‖F k x - f x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun x => ‖b x‖ₑ ^ (2 : ℝ)) ?_ ?_ hfin ?_
    · simpa using this
    · intro k
      exact ((hF k).sub hf).enorm.pow_const _
    · intro k
      filter_upwards [hFb k] with x hx
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _) |>.trans (by rw [Real.norm_eq_abs]))
    · filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun k => F k x - f x) atTop (𝓝 (f x - f x)) :=
        hx.sub tendsto_const_nhds
      rw [sub_self] at h1
      have h2 := (continuous_enorm.tendsto 0).comp h1
      rw [enorm_zero] at h2
      have h3 := (ENNReal.continuous_rpow_const (y := 2)).tendsto 0 |>.comp h2
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      exact h3
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num), h2]
  have h4 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp hF2
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
  exact h4

/-- linearity of `mulLp` in the multiplier -/
lemma mulLp_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → α → ℂ)
    (hg : ∀ i, Measurable (g i)) (hgb : ∀ i x, ‖g i x‖ ≤ 1) (G : α → ℂ) (hG : Measurable G)
    (hGb : ∀ x, ‖G x‖ ≤ 1) (hGeq : ∀ x, G x = ∑ i ∈ s, c i * g i x) (h : Lp K 2 μ) :
    mulLp G hG hGb h = ∑ i ∈ s, c i • mulLp (g i) (hg i) (hgb i) h := by
  refine Lp.ext ?_
  have hall : ∀ᵐ x ∂μ, ∀ i ∈ s, ((c i • mulLp (g i) (hg i) (hgb i) h : Lp K 2 μ) : α → K) x =
      c i • (g i x • h x) := by
    refine (Filter.eventually_all_finset s).2 fun i _ => ?_
    filter_upwards [Lp.coeFn_smul (c i) (mulLp (g i) (hg i) (hgb i) h),
      coeFn_mulLp (g i) (hg i) (hgb i) h] with x h1 h2
    rw [h1, Pi.smul_apply, h2]
  filter_upwards [coeFn_mulLp G hG hGb h, Lp_coeFn_sum s (fun i => c i • mulLp (g i) (hg i) (hgb i) h),
    hall] with x h1 h2 h3
  rw [h1, h2, Finset.sum_apply, hGeq, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h3 i hi, smul_smul]

lemma norm_mulLp_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (g : α → ℂ) (hg : Measurable g)
    (hgb : ∀ x, ‖g x‖ ≤ 1) (h : Lp K 2 μ) : ‖mulLp g hg hgb h‖ ≤ ‖h‖ := by
  have := (mulLp (K := K) (μ := μ) g hg hgb).le_opNorm h
  have h2 : ‖(mulLp (K := K) (μ := μ) g hg hgb)‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖mulLp g hg hgb h‖ ≤ ‖(mulLp (K := K) (μ := μ) g hg hgb)‖ * ‖h‖ := this
    _ ≤ 1 * ‖h‖ := by gcongr
    _ = ‖h‖ := one_mul _

section VHsec

variable {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma VH_mono {r r' : ℕ} (h : r ≤ r') : VH m r H ≤ VH m r' H := by
  unfold VH
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro f ⟨Ξ, ξ, hΞ, hf⟩
  exact ⟨Ξ, ξ, hΞ.trans h, hf⟩

lemma gen_mem_VH {r : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℝ) (ξ : H) (hΞ : Ξ.rank ≤ r)
    (f : Lp H 2 (haarO m)) (hf : f =ᵐ[haarO m] fun Q => chi Ξ Q • ξ) : f ∈ VH m r H :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Ξ, ξ, hΞ, hf⟩)

lemma VH_map_le {r r' : ℕ} (L : Lp H 2 (haarO m) →L[ℂ] Lp H 2 (haarO m))
    (hL : ∀ (Ξ : Matrix (Fin m) (Fin m) ℝ) (ξ : H) (f : Lp H 2 (haarO m)), Ξ.rank ≤ r →
      f =ᵐ[haarO m] (fun Q => chi Ξ Q • ξ) → L f ∈ VH m r' H) :
    ∀ Ψ ∈ VH m r H, L Ψ ∈ VH m r' H := by
  intro Ψ hΨ
  have h1 : Submodule.span ℂ {f : Lp H 2 (haarO m) | ∃ (Ξ : Matrix (Fin m) (Fin m) ℝ) (ξ : H),
      Ξ.rank ≤ r ∧ f =ᵐ[haarO m] fun Q => chi Ξ Q • ξ} ≤ (VH m r' H).comap (L : Lp H 2 (haarO m) →ₗ[ℂ] Lp H 2 (haarO m)) := by
    rw [Submodule.span_le]
    rintro f ⟨Ξ, ξ, hΞ, hf⟩
    exact hL Ξ ξ f hΞ hf
  have h2 := Submodule.topologicalClosure_minimal _ h1
    ((Submodule.isClosed_topologicalClosure _).preimage L.continuous)
  exact h2 hΨ

lemma VH_compLp {r : ℕ} (D : H →L[ℂ] H) : ∀ Ψ ∈ VH m r H, D.compLpL 2 (haarO m) Ψ ∈ VH m r H := by
  refine VH_map_le _ fun Ξ ξ f hΞ hf => gen_mem_VH Ξ (D ξ) hΞ _ ?_
  filter_upwards [D.coeFn_compLpL (p := 2) (μ := haarO m) f, hf] with Q h1 h2
  rw [h1, h2, map_smul]

lemma chi_mul (Ξ Ξ' : Matrix (Fin m) (Fin m) ℝ) (Q : Od m) :
    chi Ξ' Q * chi Ξ Q = chi (Ξ + Ξ') Q := by
  unfold chi
  rw [← Complex.exp_add]
  congr 1
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  push_cast; ring

lemma norm_chi (Ξ : Matrix (Fin m) (Fin m) ℝ) (Q : Od m) : ‖chi Ξ Q‖ = 1 := by
  unfold chi
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma chi_continuous (Ξ : Matrix (Fin m) (Fin m) ℝ) : Continuous (chi Ξ) := by
  unfold chi
  have h2 : Continuous fun Q : Od m => (Ξᵀ * (Q : Matrix (Fin m) (Fin m) ℝ)).trace :=
    (continuous_const.matrix_mul continuous_subtype_val).matrix_trace
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h2))

lemma rank_add_le' (A B : Matrix (Fin m) (Fin m) ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank ℝ (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
          Submodule ℝ (Fin m → ℝ)) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

lemma VH_mulChi_unused {r : ℕ} (Ξ' : Matrix (Fin m) (Fin m) ℝ) (hΞ' : Ξ'.rank ≤ 1) :
    ∀ Ψ ∈ VH m r H, mulLp (chi Ξ') (chi_continuous Ξ').measurable (fun Q => (norm_chi Ξ' Q).le) Ψ
      ∈ VH m (r + 1) H := by
  refine VH_map_le _ fun Ξ ξ f hΞ hf => gen_mem_VH (Ξ + Ξ') ξ ?_ _ ?_
  · exact (rank_add_le' Ξ Ξ').trans (Nat.add_le_add hΞ hΞ')
  · filter_upwards [coeFn_mulLp (chi Ξ') (chi_continuous Ξ').measurable
      (fun Q => (norm_chi Ξ' Q).le) f, hf] with Q h1 h2
    rw [h1, h2, smul_smul, chi_mul]


end VHsec

section Fiber

instance instSCMatrix (d : ℕ) : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

instance instSCOd (d : ℕ) : SecondCountableTopology (Od d) :=
  TopologicalSpace.Subtype.secondCountableTopology
    ((Matrix.orthogonalGroup (Fin d) ℝ : Submonoid (Matrix (Fin d) (Fin d) ℝ)) :
      Set (Matrix (Fin d) (Fin d) ℝ))

variable {d : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

lemma fib_cont (g : Od d → Y → ℂ) (hg : ∀ Q, Measurable (g Q)) (hgb : ∀ Q y, ‖g Q y‖ ≤ 1)
    (hc : ∀ y, Continuous fun Q => g Q y) (h : Lp E 2 ν) :
    Continuous fun Q => mulLp (g Q) (hg Q) (hgb Q) h := by
  rw [continuous_iff_seqContinuous]
  intro Qs Q hQs
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hcongr : ∀ k, eLpNorm (⇑(mulLp (g (Qs k)) (hg _) (hgb _) h) - ⇑(mulLp (g Q) (hg Q) (hgb Q) h)) 2 ν
      = eLpNorm (fun y => (g (Qs k) y - g Q y) • h y) 2 ν := by
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [coeFn_mulLp (g (Qs k)) (hg _) (hgb _) h, coeFn_mulLp (g Q) (hg Q) (hgb Q) h]
      with y h1 h2
    rw [Pi.sub_apply, h1, h2, sub_smul]
  refine Tendsto.congr (fun k => (hcongr k).symm) ?_
  exact tendsto_eLpNorm_mul (fun k => g (Qs k)) (fun k => hg _) (fun k => hgb _) (g Q) (hg Q)
    (hgb Q) (ae_of_all _ fun y => ((hc y).tendsto Q).comp hQs) h

lemma fib_aesm (F : Od d → Lp E 2 ν →L[ℂ] Lp E 2 ν) (hF : ∀ h, Continuous fun Q => F Q h)
    (Ψ : Lp (Lp E 2 ν) 2 (haarO d)) :
    AEStronglyMeasurable (fun Q => F Q (Ψ Q)) (haarO d) := by
  classical
  obtain ⟨f', hf', heq⟩ := Lp.aestronglyMeasurable Ψ
  have hsm : StronglyMeasurable fun Q => F Q (f' Q) := by
    have h1 : ∀ n, StronglyMeasurable fun Q => F Q (hf'.approx n Q) := by
      intro n
      have heq2 : (fun Q => F Q (hf'.approx n Q)) = fun Q => ∑ h ∈ (hf'.approx n).range,
          if hf'.approx n Q = h then F Q h else 0 := by
        funext Q
        rw [Finset.sum_eq_single (hf'.approx n Q)]
        · simp
        · intro b _ hb; rw [if_neg (Ne.symm hb)]
        · intro hQ; exact absurd (SimpleFunc.mem_range_self _ _) hQ
      rw [heq2]
      apply Finset.stronglyMeasurable_fun_sum
      intro h _
      exact StronglyMeasurable.ite (SimpleFunc.measurableSet_fiber _ _) (hF h).stronglyMeasurable
        stronglyMeasurable_const
    refine stronglyMeasurable_of_tendsto atTop h1 ?_
    rw [tendsto_pi_nhds]
    intro Q
    exact ((F Q).continuous.tendsto _).comp (hf'.tendsto_approx Q)
  refine ⟨_, hsm, ?_⟩
  filter_upwards [heq] with Q hQ
  rw [hQ]

lemma memLp_fib (F : Od d → Lp E 2 ν →L[ℂ] Lp E 2 ν) (hF : ∀ h, Continuous fun Q => F Q h)
    (hFn : ∀ Q h, ‖F Q h‖ ≤ ‖h‖) (Ψ : Lp (Lp E 2 ν) 2 (haarO d)) :
    MemLp (fun Q => F Q (Ψ Q)) 2 (haarO d) :=
  (Lp.memLp Ψ).of_le (fib_aesm F hF Ψ) (ae_of_all _ fun Q => hFn Q _)

/-- the operator `Ψ ↦ (Q ↦ F Q (Ψ Q))` -/
noncomputable def TOp (F : Od d → Lp E 2 ν →L[ℂ] Lp E 2 ν) (hF : ∀ h, Continuous fun Q => F Q h)
    (hFn : ∀ Q h, ‖F Q h‖ ≤ ‖h‖) :
    Lp (Lp E 2 ν) 2 (haarO d) →L[ℂ] Lp (Lp E 2 ν) 2 (haarO d) :=
  LinearMap.mkContinuous
    { toFun := fun Ψ => (memLp_fib F hF hFn Ψ).toLp _
      map_add' := fun Ψ Φ => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_fib F hF hFn (Ψ + Φ)),
          Lp.coeFn_add ((memLp_fib F hF hFn Ψ).toLp _) ((memLp_fib F hF hFn Φ).toLp _),
          MemLp.coeFn_toLp (memLp_fib F hF hFn Ψ), MemLp.coeFn_toLp (memLp_fib F hF hFn Φ),
          Lp.coeFn_add Ψ Φ] with Q h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [h5, Pi.add_apply, map_add]
      map_smul' := fun c Ψ => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_fib F hF hFn (c • Ψ)),
          Lp.coeFn_smul c ((memLp_fib F hF hFn Ψ).toLp _),
          MemLp.coeFn_toLp (memLp_fib F hF hFn Ψ), Lp.coeFn_smul c Ψ] with Q h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        simp only [h4, Pi.smul_apply, map_smul] }
    1 (fun Ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Lp.norm_toLp, Lp.norm_def]
      apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top Ψ)
      apply eLpNorm_mono
      intro Q
      exact hFn Q _)

lemma coeFn_TOp (F : Od d → Lp E 2 ν →L[ℂ] Lp E 2 ν) (hF : ∀ h, Continuous fun Q => F Q h)
    (hFn : ∀ Q h, ‖F Q h‖ ≤ ‖h‖) (Ψ : Lp (Lp E 2 ν) 2 (haarO d)) :
    (TOp F hF hFn Ψ : Od d → Lp E 2 ν) =ᵐ[haarO d] fun Q => F Q (Ψ Q) := by
  unfold TOp
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

end Fiber

section ExpPhase

variable {d : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

noncomputable def xq (q : Y → Fin d → ℝ) (Q : Od d) (y : Y) : ℝ :=
  q y ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q y)

noncomputable def gexp (q : Y → Fin d → ℝ) (τ : Y → ℝ) (ω : ℝ) (Q : Od d) (y : Y) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * ((xq q Q y - τ y : ℝ) : ℂ))

lemma norm_gexp (q : Y → Fin d → ℝ) (τ : Y → ℝ) (ω : ℝ) (Q : Od d) (y : Y) :
    ‖gexp q τ ω Q y‖ = 1 := by
  unfold gexp
  rw [show Complex.I * (ω : ℂ) * ((xq q Q y - τ y : ℝ) : ℂ) =
    ((ω * (xq q Q y - τ y) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma xq_meas {q : Y → Fin d → ℝ} (hq : Measurable q) (Q : Od d) : Measurable (xq q Q) := by
  have hqi : ∀ i, Measurable fun y => q y i := fun i => (measurable_pi_apply i).comp hq
  unfold xq
  simp only [dotProduct, mulVec]
  exact Finset.measurable_sum _ fun i _ => (hqi i).mul
    (Finset.measurable_sum _ fun j _ => measurable_const.mul (hqi j))

lemma gexp_meas {q : Y → Fin d → ℝ} {τ : Y → ℝ} (hq : Measurable q) (hτ : Measurable τ) (ω : ℝ)
    (Q : Od d) : Measurable (gexp q τ ω Q) := by
  unfold gexp
  exact Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp ((xq_meas hq Q).sub hτ)))

lemma xq_cont_v (Q : Od d) : Continuous fun v : Fin d → ℝ =>
    v ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ v) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

lemma gexp_cont (q : Y → Fin d → ℝ) (τ : Y → ℝ) (ω : ℝ) (y : Y) :
    Continuous fun Q : Od d => gexp q τ ω Q y := by
  unfold gexp xq
  have h1 : Continuous fun Q : Od d => q y ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q y) :=
    continuous_const.dotProduct (continuous_subtype_val.matrix_mulVec continuous_const)
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (h1.sub continuous_const)))

noncomputable def fibE {q : Y → Fin d → ℝ} {τ : Y → ℝ} (hq : Measurable q) (hτ : Measurable τ)
    (ω : ℝ) (Q : Od d) : Lp E 2 ν →L[ℂ] Lp E 2 ν :=
  mulLp (gexp q τ ω Q) (gexp_meas hq hτ ω Q) (fun y => (norm_gexp q τ ω Q y).le)

lemma fibE_cont {q : Y → Fin d → ℝ} {τ : Y → ℝ} (hq : Measurable q) (hτ : Measurable τ) (ω : ℝ)
    (h : Lp E 2 ν) : Continuous fun Q : Od d => fibE hq hτ ω Q h :=
  fib_cont (gexp q τ ω) (gexp_meas hq hτ ω) (fun Q y => (norm_gexp q τ ω Q y).le)
    (gexp_cont q τ ω) h

lemma fibE_norm {q : Y → Fin d → ℝ} {τ : Y → ℝ} (hq : Measurable q) (hτ : Measurable τ) (ω : ℝ)
    (Q : Od d) (h : Lp E 2 ν) : ‖fibE hq hτ ω Q h‖ ≤ ‖h‖ :=
  norm_mulLp_le _ _ _ h

/-- the exponential phase operator on `L²(O(d); L²(Y; E))` -/
noncomputable def TE {q : Y → Fin d → ℝ} {τ : Y → ℝ} (hq : Measurable q) (hτ : Measurable τ)
    (ω : ℝ) : Lp (Lp E 2 ν) 2 (haarO d) →L[ℂ] Lp (Lp E 2 ν) 2 (haarO d) :=
  TOp (fibE hq hτ ω) (fibE_cont hq hτ ω) (fibE_norm hq hτ ω)

lemma chi_smul_vecMulVec' (q : Fin d → ℝ) (t : ℝ) (Q : Od d) :
    chi (t • vecMulVec q q) Q = Complex.exp (Complex.I * (t : ℂ) *
      ((q ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q) : ℝ) : ℂ)) := by
  unfold chi
  have htr : ((t • vecMulVec q q)ᵀ * (Q : Matrix (Fin d) (Fin d) ℝ)).trace =
      t * (q ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q)) := by
    rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [htr]; push_cast; ring_nf

lemma rank_smul_vecMulVec_le' (q : Fin d → ℝ) (t : ℝ) : (t • vecMulVec q q).rank ≤ 1 := by
  have : t • vecMulVec q q = vecMulVec (t • q) q := by
    ext i j; simp [vecMulVec_apply, mul_assoc]
  rw [this]; exact Matrix.rank_vecMulVec_le _ _

/-- the exponential phase raises the Fourier rank by at most one -/
lemma VH_TE {q : Y → Fin d → ℝ} {τ : Y → ℝ} (hq : Measurable q) (hτ : Measurable τ) (ω : ℝ)
    {r : ℕ} : ∀ Ψ ∈ VH d r (Lp E 2 ν), TE (ν := ν) (E := E) hq hτ ω Ψ ∈ VH d (r + 1) (Lp E 2 ν) := by
  classical
  refine VH_map_le _ fun Ξ ξ f hΞ hf => ?_
  have hsm := hq.stronglyMeasurable
  let qs := hsm.approx
  have hqs_meas : ∀ k, Measurable (qs k : Y → Fin d → ℝ) := fun k => (qs k).measurable
  -- the pieces
  let ind : ℕ → (Fin d → ℝ) → Y → ℂ := fun k v y =>
    if qs k y = v then Complex.exp (-(Complex.I * (ω : ℂ) * (τ y : ℂ))) else 0
  have hind_meas : ∀ k v, Measurable (ind k v) := fun k v =>
    Measurable.ite (SimpleFunc.measurableSet_fiber (qs k) v)
      (Complex.measurable_exp.comp ((measurable_const.mul
        (Complex.measurable_ofReal.comp hτ)).neg)) measurable_const
  have hind_norm : ∀ k v y, ‖ind k v y‖ ≤ 1 := by
    intro k v y
    simp only [ind]
    split_ifs
    · rw [show -(Complex.I * (ω : ℂ) * (τ y : ℂ)) = ((-(ω * τ y)) : ℝ) * Complex.I by
        push_cast; ring]
      rw [Complex.norm_exp_ofReal_mul_I]
    · simp
  let ξkv : ℕ → (Fin d → ℝ) → Lp E 2 ν := fun k v => mulLp (ind k v) (hind_meas k v)
    (hind_norm k v) ξ
  -- identity for the simple approximation
  have hI3 : ∀ k (Q : Od d), mulLp (gexp (qs k : Y → Fin d → ℝ) τ ω Q)
      (gexp_meas (hqs_meas k) hτ ω Q) (fun y => (norm_gexp _ τ ω Q y).le) ξ =
      ∑ v ∈ (qs k).range, Complex.exp (Complex.I * (ω : ℂ) *
        ((v ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ v) : ℝ) : ℂ)) • ξkv k v := by
    intro k Q
    refine mulLp_sum _ _ (ind k) (hind_meas k) (hind_norm k) _ _ _ (fun y => ?_) ξ
    rw [Finset.sum_eq_single (qs k y)]
    · simp only [ind, if_pos rfl, gexp, xq]
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    · intro b _ hb
      simp only [ind, if_neg (Ne.symm hb), mul_zero]
    · intro hy; exact absurd (SimpleFunc.mem_range_self _ _) hy
  -- the approximating elements
  let term : ℕ → (Fin d → ℝ) → C(Od d, Lp E 2 ν) := fun k v =>
    ⟨fun Q => chi (Ξ + ω • vecMulVec v v) Q • ξkv k v,
      (chi_continuous _).smul continuous_const⟩
  let G : ℕ → Lp (Lp E 2 ν) 2 (haarO d) := fun k =>
    ∑ v ∈ (qs k).range, ContinuousMap.toLp 2 (haarO d) ℂ (term k v)
  have hGmem : ∀ k, G k ∈ VH d (r + 1) (Lp E 2 ν) := by
    intro k
    refine Submodule.sum_mem _ fun v _ => gen_mem_VH (Ξ + ω • vecMulVec v v) (ξkv k v) ?_ _
      (ContinuousMap.coeFn_toLp _ _)
    exact (rank_add_le' _ _).trans (Nat.add_le_add hΞ (rank_smul_vecMulVec_le' v ω))
  have hGae : ∀ k, (G k : Od d → Lp E 2 ν) =ᵐ[haarO d] fun Q => chi Ξ Q •
      mulLp (gexp (qs k : Y → Fin d → ℝ) τ ω Q) (gexp_meas (hqs_meas k) hτ ω Q)
        (fun y => (norm_gexp _ τ ω Q y).le) ξ := by
    intro k
    have hall : ∀ᵐ Q ∂haarO d, ∀ v ∈ (qs k).range,
        (ContinuousMap.toLp 2 (haarO d) ℂ (term k v) : Od d → Lp E 2 ν) Q = term k v Q :=
      (Filter.eventually_all_finset _).2 fun v _ => ContinuousMap.coeFn_toLp _ _
    filter_upwards [Lp_coeFn_sum (qs k).range (fun v => ContinuousMap.toLp 2 (haarO d) ℂ (term k v)),
      hall] with Q h1 h2
    rw [h1, Finset.sum_apply, hI3 k Q, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [h2 v hv]
    simp only [term, ContinuousMap.coe_mk]
    rw [smul_smul, ← chi_mul, chi_smul_vecMulVec', mul_comm]
  -- the limit
  have hTf : (TE (ν := ν) (E := E) hq hτ ω f : Od d → Lp E 2 ν) =ᵐ[haarO d]
      fun Q => chi Ξ Q • fibE (ν := ν) (E := E) hq hτ ω Q ξ := by
    filter_upwards [coeFn_TOp (fibE (ν := ν) (E := E) hq hτ ω) (fibE_cont hq hτ ω)
      (fibE_norm hq hτ ω) f, hf] with Q h1 h2
    unfold TE
    rw [h1, h2, map_smul]
  have hconvQ : ∀ Q : Od d, Tendsto (fun k => chi Ξ Q •
      mulLp (gexp (qs k : Y → Fin d → ℝ) τ ω Q) (gexp_meas (hqs_meas k) hτ ω Q)
        (fun y => (norm_gexp _ τ ω Q y).le) ξ) atTop
      (𝓝 (chi Ξ Q • fibE (ν := ν) (E := E) hq hτ ω Q ξ)) := by
    intro Q
    refine Tendsto.const_smul ?_ _
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hcongr : ∀ k, eLpNorm (⇑(mulLp (gexp (qs k : Y → Fin d → ℝ) τ ω Q)
        (gexp_meas (hqs_meas k) hτ ω Q) (fun y => (norm_gexp _ τ ω Q y).le) ξ) -
        ⇑(fibE (ν := ν) (E := E) hq hτ ω Q ξ)) 2 ν =
        eLpNorm (fun y => (gexp (qs k : Y → Fin d → ℝ) τ ω Q y - gexp q τ ω Q y) • ξ y) 2 ν := by
      intro k
      apply eLpNorm_congr_ae
      filter_upwards [coeFn_mulLp (gexp (qs k : Y → Fin d → ℝ) τ ω Q)
          (gexp_meas (hqs_meas k) hτ ω Q) (fun y => (norm_gexp _ τ ω Q y).le) ξ,
        coeFn_mulLp (gexp q τ ω Q) (gexp_meas hq hτ ω Q) (fun y => (norm_gexp q τ ω Q y).le) ξ]
        with y h1 h2
      unfold fibE
      rw [Pi.sub_apply, h1, h2, sub_smul]
    refine Tendsto.congr (fun k => (hcongr k).symm) ?_
    refine tendsto_eLpNorm_mul (fun k => gexp (qs k : Y → Fin d → ℝ) τ ω Q)
      (fun k => gexp_meas (hqs_meas k) hτ ω Q) (fun k y => (norm_gexp _ τ ω Q y).le)
      (gexp q τ ω Q) (gexp_meas hq hτ ω Q) (fun y => (norm_gexp q τ ω Q y).le)
      (ae_of_all _ fun y => ?_) ξ
    have hv : Continuous fun v : Fin d → ℝ => Complex.exp (Complex.I * (ω : ℂ) *
        ((v ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ v) - τ y : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((xq_cont_v Q).sub continuous_const)))
    exact (hv.tendsto (q y)).comp (hsm.tendsto_approx y)
  have hGt : Tendsto G atTop (𝓝 (TE (ν := ν) (E := E) hq hτ ω f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hcont_k : ∀ k, Continuous fun Q : Od d => chi Ξ Q •
        mulLp (gexp (qs k : Y → Fin d → ℝ) τ ω Q) (gexp_meas (hqs_meas k) hτ ω Q)
          (fun y => (norm_gexp _ τ ω Q y).le) ξ := fun k =>
      (chi_continuous _).smul (fib_cont _ _ _ (gexp_cont _ τ ω) ξ)
    have hcont : Continuous fun Q : Od d => chi Ξ Q • fibE (ν := ν) (E := E) hq hτ ω Q ξ :=
      (chi_continuous _).smul (fibE_cont hq hτ ω ξ)
    have h := tendsto_eLpNorm_dom (μ := haarO d) _ _ (fun k => (hcont_k k).aestronglyMeasurable)
      hcont.aestronglyMeasurable (fun _ => 2 * ‖ξ‖) (memLp_const _)
      (fun k => ae_of_all _ fun Q => by
        calc _ ≤ ‖chi Ξ Q • mulLp (gexp (qs k : Y → Fin d → ℝ) τ ω Q)
              (gexp_meas (hqs_meas k) hτ ω Q) (fun y => (norm_gexp _ τ ω Q y).le) ξ‖ +
              ‖chi Ξ Q • fibE (ν := ν) (E := E) hq hτ ω Q ξ‖ := norm_sub_le _ _
          _ ≤ ‖ξ‖ + ‖ξ‖ := by
            rw [norm_smul, norm_smul, norm_chi, one_mul, one_mul]
            exact add_le_add (norm_mulLp_le _ _ _ ξ) (fibE_norm hq hτ ω Q ξ)
          _ = 2 * ‖ξ‖ := by ring)
      (ae_of_all _ hconvQ)
    refine h.congr' (Eventually.of_forall fun k => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [hGae k, hTf] with Q h1 h2
    rw [Pi.sub_apply, h1, h2]
  have hcl : IsClosed (VH d (r + 1) (Lp E 2 ν) : Set (Lp (Lp E 2 ν) 2 (haarO d))) := by
    unfold VH; exact Submodule.isClosed_topologicalClosure _
  exact hcl.mem_of_tendsto hGt (Eventually.of_forall hGmem)

end ExpPhase

section Phase

variable {d : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

noncomputable def phiY (q : Y → Fin d → ℝ) (τ : Y → ℝ) (Q : Od d) (y : Y) : ℂ :=
  phase (q y) (τ y) Q

lemma phiY_meas {q : Y → Fin d → ℝ} {τ : Y → ℝ} (hq : Measurable q) (hτ : Measurable τ)
    (Q : Od d) : Measurable (phiY q τ Q) := by
  have : phiY q τ Q = fun y => if xq q Q y ≤ τ y then (-1 : ℂ) else 1 := by
    funext y; rfl
  rw [this]
  exact Measurable.ite (measurableSet_le (xq_meas hq Q) hτ) measurable_const measurable_const

lemma norm_phiY_le (q : Y → Fin d → ℝ) (τ : Y → ℝ) (Q : Od d) (y : Y) : ‖phiY q τ Q y‖ ≤ 1 := by
  unfold phiY phase; split_ifs <;> simp

/-- multiplication by the threshold phase raises the Fourier rank by at most one -/
lemma KEY {q : Y → Fin d → ℝ} {τ : Y → ℝ} (hq : Measurable q) (hτ : Measurable τ) {r : ℕ} :
    ∀ Ψ ∈ VH d r (Lp E 2 ν), ∃ Φ ∈ VH d (r + 1) (Lp E 2 ν),
      Φ =ᵐ[haarO d] fun Q => mulLp (phiY q τ Q) (phiY_meas hq hτ Q) (norm_phiY_le q τ Q) (Ψ Q) := by
  intro Ψ hΨ
  obtain ⟨c, ω, hb, hlim⟩ := StepApprox.universal
  let Φa : ℕ → Lp (Lp E 2 ν) 2 (haarO d) := fun a =>
    ∑ j ∈ Finset.Icc (-(a : ℤ)) a, c a j • TE (ν := ν) (E := E) hq hτ (ω a * j) Ψ
  have hΦmem : ∀ a, Φa a ∈ VH d (r + 1) (Lp E 2 ν) := fun a =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (VH_TE hq hτ _ Ψ hΨ)
  let P : ℕ → Od d → Y → ℂ := fun a Q y => StepApprox.trig a (c a) (ω a) (xq q Q y - τ y)
  have hPmeas : ∀ a Q, Measurable (P a Q) := fun a Q =>
    (StepApprox.trig_continuous _ _ _).measurable.comp ((xq_meas hq Q).sub hτ)
  have hPb : ∀ a Q y, ‖P a Q y‖ ≤ 1 := fun a Q y => hb a _
  have hPeq : ∀ a Q y, P a Q y = ∑ j ∈ Finset.Icc (-(a : ℤ)) a,
      c a j * gexp q τ (ω a * j) Q y := by
    intro a Q y
    simp only [P, StepApprox.trig, gexp, xq]
  have hΦae : ∀ a, (Φa a : Od d → Lp E 2 ν) =ᵐ[haarO d]
      fun Q => mulLp (P a Q) (hPmeas a Q) (hPb a Q) (Ψ Q) := by
    intro a
    have hall : ∀ᵐ Q ∂haarO d, ∀ j ∈ Finset.Icc (-(a : ℤ)) a,
        ((c a j • TE (ν := ν) (E := E) hq hτ (ω a * j) Ψ : Lp (Lp E 2 ν) 2 (haarO d)) :
          Od d → Lp E 2 ν) Q = c a j • fibE (ν := ν) (E := E) hq hτ (ω a * j) Q (Ψ Q) := by
      refine (Filter.eventually_all_finset _).2 fun j _ => ?_
      filter_upwards [Lp.coeFn_smul (c a j) (TE (ν := ν) (E := E) hq hτ (ω a * j) Ψ),
        coeFn_TOp (fibE (ν := ν) (E := E) hq hτ (ω a * j)) (fibE_cont hq hτ _)
          (fibE_norm hq hτ _) Ψ] with Q h1 h2
      rw [h1, Pi.smul_apply]
      unfold TE
      rw [h2]
    filter_upwards [Lp_coeFn_sum (Finset.Icc (-(a : ℤ)) a)
        (fun j => c a j • TE (ν := ν) (E := E) hq hτ (ω a * j) Ψ), hall] with Q h1 h2
    rw [h1, Finset.sum_apply, mulLp_sum (Finset.Icc (-(a : ℤ)) a) (c a)
      (fun j => gexp q τ (ω a * j) Q) (fun j => gexp_meas hq hτ _ Q)
      (fun j y => (norm_gexp _ _ _ Q y).le) (P a Q) (hPmeas a Q) (hPb a Q) (hPeq a Q) (Ψ Q)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h2 j hj]
    rfl
  have hconv : ∀ (Q : Od d) (h : Lp E 2 ν), Tendsto (fun a => mulLp (P a Q) (hPmeas a Q)
      (hPb a Q) h) atTop (𝓝 (mulLp (phiY q τ Q) (phiY_meas hq hτ Q) (norm_phiY_le q τ Q) h)) := by
    intro Q h
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hcongr : ∀ a, eLpNorm (⇑(mulLp (P a Q) (hPmeas a Q) (hPb a Q) h) -
        ⇑(mulLp (phiY q τ Q) (phiY_meas hq hτ Q) (norm_phiY_le q τ Q) h)) 2 ν =
        eLpNorm (fun y => (P a Q y - phiY q τ Q y) • h y) 2 ν := by
      intro a
      apply eLpNorm_congr_ae
      filter_upwards [coeFn_mulLp (P a Q) (hPmeas a Q) (hPb a Q) h,
        coeFn_mulLp (phiY q τ Q) (phiY_meas hq hτ Q) (norm_phiY_le q τ Q) h] with y h1 h2
      rw [Pi.sub_apply, h1, h2, sub_smul]
    refine Tendsto.congr (fun a => (hcongr a).symm) ?_
    refine tendsto_eLpNorm_mul (fun a => P a Q) (fun a => hPmeas a Q) (fun a => hPb a Q) _
      (phiY_meas hq hτ Q) (norm_phiY_le q τ Q) (ae_of_all _ fun y => ?_) h
    have h1 := hlim (xq q Q y - τ y)
    have he : (if xq q Q y - τ y ≤ 0 then (-1 : ℂ) else 1) = phiY q τ Q y := by
      simp only [phiY, phase, sub_nonpos, xq]
    rw [he] at h1; exact h1
  let L : Od d → Lp E 2 ν := fun Q =>
    mulLp (phiY q τ Q) (phiY_meas hq hτ Q) (norm_phiY_le q τ Q) (Ψ Q)
  have hLlim : ∀ᵐ Q ∂haarO d, Tendsto (fun a => (Φa a : Od d → Lp E 2 ν) Q) atTop (𝓝 (L Q)) := by
    have hall : ∀ᵐ Q ∂haarO d, ∀ a, (Φa a : Od d → Lp E 2 ν) Q =
        mulLp (P a Q) (hPmeas a Q) (hPb a Q) (Ψ Q) := ae_all_iff.2 hΦae
    filter_upwards [hall] with Q hQ
    simp only [hQ]
    exact hconv Q (Ψ Q)
  have hLm : AEStronglyMeasurable L (haarO d) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun a => Lp.aestronglyMeasurable (Φa a)) hLlim
  have hLmem : MemLp L 2 (haarO d) :=
    (Lp.memLp Ψ).of_le hLm (ae_of_all _ fun Q => norm_mulLp_le _ _ _ _)
  refine ⟨hLmem.toLp L, ?_, hLmem.coeFn_toLp⟩
  have ht : Tendsto Φa atTop (𝓝 (hLmem.toLp L)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have h := tendsto_eLpNorm_dom (μ := haarO d) (fun a => (Φa a : Od d → Lp E 2 ν)) L
      (fun a => Lp.aestronglyMeasurable _) hLm (fun Q => 2 * ‖Ψ Q‖)
      ((Lp.memLp Ψ).norm.const_mul 2) (fun a => ?_) hLlim
    · refine h.congr' (Eventually.of_forall fun a => ?_)
      apply eLpNorm_congr_ae
      filter_upwards [hLmem.coeFn_toLp] with Q hQ
      rw [Pi.sub_apply, hQ]
    · filter_upwards [hΦae a] with Q hQ
      rw [hQ]
      calc _ ≤ ‖mulLp (P a Q) (hPmeas a Q) (hPb a Q) (Ψ Q)‖ + ‖L Q‖ := norm_sub_le _ _
        _ ≤ ‖Ψ Q‖ + ‖Ψ Q‖ := add_le_add (norm_mulLp_le _ _ _ _) (norm_mulLp_le _ _ _ _)
        _ = 2 * ‖Ψ Q‖ := by ring
  have hcl : IsClosed (VH d (r + 1) (Lp E 2 ν) : Set (Lp (Lp E 2 ν) 2 (haarO d))) := by
    unfold VH; exact Submodule.isClosed_topologicalClosure _
  exact hcl.mem_of_tendsto ht (Eventually.of_forall hΦmem)

end Phase

section Oracle

variable {d : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℂ W]

lemma coeFn_flipOn' (S : Set Y) (hS : MeasurableSet S) (h : QReg ν W) :
    (flipOn ν W S hS h : Y → PiLp 2 fun _ : Bool => W) =ᵐ[ν] flipFun W S h :=
  MemLp.coeFn_toLp (memLp_flipFun ν W hS (Lp.memLp h))

open scoped Classical in
lemma thr_decomp {q : Y → Fin d → ℝ} {τ : Y → ℝ} (hq : Measurable q) (hτ : Measurable τ)
    (Q : Od d) (h : QReg ν W) :
    thresholdOracle ν W hq hτ Q h = h + (1 / 2 : ℂ) • (flipOn ν W Set.univ MeasurableSet.univ h - h)
      - (1 / 2 : ℂ) • mulLp (phiY q τ Q) (phiY_meas hq hτ Q) (norm_phiY_le q τ Q)
        (flipOn ν W Set.univ MeasurableSet.univ h - h) := by
  refine Lp.ext ?_
  set D := flipOn ν W Set.univ MeasurableSet.univ h - h with hD
  set M := mulLp (phiY q τ Q) (phiY_meas hq hτ Q) (norm_phiY_le q τ Q) D with hM
  filter_upwards [coeFn_flipOn' (ν := ν) (W := W) (thresholdSet q τ Q)
      (measurableSet_thresholdSet hq hτ Q) h,
    Lp.coeFn_sub (h + (1 / 2 : ℂ) • D) ((1 / 2 : ℂ) • M), Lp.coeFn_add h ((1 / 2 : ℂ) • D),
    Lp.coeFn_smul (1 / 2 : ℂ) D, Lp.coeFn_smul (1 / 2 : ℂ) M,
    coeFn_mulLp (phiY q τ Q) (phiY_meas hq hτ Q) (norm_phiY_le q τ Q) D,
    Lp.coeFn_sub (flipOn ν W Set.univ MeasurableSet.univ h) h,
    coeFn_flipOn' (ν := ν) (W := W) Set.univ MeasurableSet.univ h] with y h1 h2 h3 h4 h5 h6 h7 h8
  unfold thresholdOracle
  rw [h1, h2, Pi.sub_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, Pi.smul_apply, h6, h7,
    Pi.sub_apply, h8]
  have hfu : flipFun W Set.univ (⇑h) y = swapBit W (h y) := by
    unfold flipFun; rw [if_pos (Set.mem_univ y)]
  rw [hfu]
  by_cases hy : y ∈ thresholdSet q τ Q
  · have hph : phiY q τ Q y = -1 := by
      unfold phiY phase
      rw [if_pos (show q y ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q y) ≤ τ y from hy)]
    unfold flipFun
    rw [if_pos hy, hph]
    module
  · have hph : phiY q τ Q y = 1 := by
      unfold phiY phase
      rw [if_neg (show ¬ q y ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ q y) ≤ τ y from hy)]
    unfold flipFun
    rw [if_neg hy, hph]
    module

end Oracle

lemma Ar_mono {n r r' : ℕ} (h : r ≤ r') : Ar n r ≤ Ar n r' := by
  unfold Ar
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro f ⟨Ξ, hΞ, hf⟩
  exact ⟨Ξ, hΞ.trans h, hf⟩

lemma det_cases {d : ℕ} (Q : Od d) :
    (Q : Matrix (Fin d) (Fin d) ℝ).det = 1 ∨ (Q : Matrix (Fin d) (Fin d) ℝ).det = -1 := by
  have hQ : (Q : Matrix (Fin d) (Fin d) ℝ) * Matrix.transpose (Q : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n := Fin d) (R := ℝ)).mp Q.2
  have := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  exact mul_self_eq_one_iff.mp this

theorem thr_cost {d : ℕ} {Y : Type} [MeasurableSpace Y] (ν : Measure Y) {q : Y → Fin d → ℝ}
    {τ : Y → ℝ} (hq : Measurable q) (hτ : Measurable τ) (W : Type) [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] :
    HasFourierRankCost (fun Q : Od d => thresholdOracle ν W hq hτ Q) 1 := by
  intro r Ψ hΨ
  let D : QReg ν W →L[ℂ] QReg ν W :=
    ((flipOn ν W Set.univ MeasurableSet.univ).toContinuousLinearEquiv : QReg ν W →L[ℂ] QReg ν W) -
      ContinuousLinearMap.id ℂ _
  let Ψ' := D.compLpL 2 (haarO d) Ψ
  have hΨ' : Ψ' ∈ VH d r (QReg ν W) := VH_compLp D Ψ hΨ
  obtain ⟨Φ', hΦ'mem, hΦ'ae⟩ := KEY (ν := ν) (E := PiLp 2 fun _ : Bool => W) hq hτ Ψ' hΨ'
  let Φ := Ψ + (1 / 2 : ℂ) • Ψ' - (1 / 2 : ℂ) • Φ'
  have hmem : Φ ∈ VH d (r + 1) (QReg ν W) :=
    Submodule.sub_mem _ (Submodule.add_mem _ (VH_mono (Nat.le_succ r) hΨ)
      (Submodule.smul_mem _ _ (VH_mono (Nat.le_succ r) hΨ'))) (Submodule.smul_mem _ _ hΦ'mem)
  have hae : (Φ : Od d → QReg ν W) =ᵐ[haarO d] fun Q => thresholdOracle ν W hq hτ Q (Ψ Q) := by
    filter_upwards [Lp.coeFn_sub (Ψ + (1 / 2 : ℂ) • Ψ') ((1 / 2 : ℂ) • Φ'),
      Lp.coeFn_add Ψ ((1 / 2 : ℂ) • Ψ'), Lp.coeFn_smul (1 / 2 : ℂ) Ψ',
      Lp.coeFn_smul (1 / 2 : ℂ) Φ', D.coeFn_compLpL (p := 2) (μ := haarO d) Ψ, hΦ'ae]
      with Q h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Pi.smul_apply, h6, h5,
      thr_decomp]
    rfl
  refine ⟨⟨Φ, hmem, hae⟩, ⟨Φ, hmem, ?_⟩⟩
  filter_upwards [hae] with Q hQ
  rw [hQ]
  rfl

end C45Aux

open C45Aux in
/-- Corollary 4.5 (continuous exact-membership determinant lower bound). -/
theorem solution {d : ℕ} (hd : 2 ≤ d) (hev : Even d) {Y : Type} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] {q : Y → Fin d → ℝ} {τ : Y → ℝ} (hq : Measurable q)
    (hτ : Measurable τ) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] (A : QueryAlg (QReg ν W) Bool)
    (hsucc : 1 / 2 < ∫ Q : Od d, A.outcomeProb (fun _ => thresholdOracle ν W hq hτ Q)
      {b | boolSign b = (Q : Matrix (Fin d) (Fin d) ℝ).det} ∂haarO d) :
    (d : ℝ) / 2 ≤ A.T := by
  by_contra hlt
  push_neg at hlt
  have hT : 2 * A.T ≤ d - 1 := by
    have h1 : ((2 * A.T : ℕ) : ℝ) < (d : ℝ) := by push_cast; linarith
    have h2 : 2 * A.T < d := by exact_mod_cast h1
    omega
  have hcost := thr_cost ν hq hτ W
  have h33 := theorem_3_3 A.toQueryCircuit (fun Q _ => thresholdOracle ν W hq hτ Q)
    (fun _ => 1) (fun _ => hcost)
  have hsum : (∑ _j : Fin A.T, (1 : ℕ)) = A.T := by simp
  rw [hsum] at h33
  have h34 := lemma_3_4 (n := d) (by omega)
  have hdetm : Measurable fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ).det :=
    (continuous_subtype_val.matrix_det).measurable
  have horth : ∀ f ∈ Ar d (2 * A.T),
      ∫ Q, (((Q : Matrix (Fin d) (Fin d) ℝ).det : ℝ) : ℂ) * f Q ∂haarO d = 0 :=
    fun f hf => h34.2.2 f (Ar_mono hT hf)
  have hval := h33.2.2 (fun Q => (Q : Matrix (Fin d) (Fin d) ℝ).det) hdetm det_cases horth A.meas
  have hval' : ∫ Q : Od d, A.outcomeProb (fun _ => thresholdOracle ν W hq hτ Q)
      {b | boolSign b = (Q : Matrix (Fin d) (Fin d) ℝ).det} ∂haarO d = 1 / 2 := hval
  rw [hval'] at hsucc
  exact lt_irrefl _ hsucc
