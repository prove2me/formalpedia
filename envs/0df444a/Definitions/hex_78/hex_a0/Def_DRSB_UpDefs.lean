-- Prove2me | Definitions.hex_78.hex_a0.Def_DRSB_UpDefs
-- name    : DRSB_UpDefs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:42:11.020379+00:00
-- url     : https://prove2.me/theorems/78a0d37f-435e-5749-a797-8d12f98d9343
-- title:
--   Processes of the upper bound
-- statement:
--   Total effort $e_t=\alpha_t\cdot\mathbf 1$, volatility $u_t=|\sigma(\beta_t)|^2$, $w_t=w(t,e_t)$, $k_tc_1(\alpha_t)$ and the consumer's disutility $D=e^{-r(\xi+\int_0^T(\kappa X_s-c(\nu_s))ds)}$, with progressivity, bounds, measurability and the identity $\int_0^TX_s\,ds=TX_0-\int_0^T(T-s)e_s\,ds+\int_0^T(M_s-M_0)\,ds+TM_0$.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_e4.hex_bb.Def_DRSB_Model
import Definitions.hex_b4.hex_40.Def_DRSB_SICore
import Definitions.hex_4c.hex_a2.Def_DRSB_SILin
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.SecondBest
namespace DRX
variable {N d : ℕ}
def eP (P : Params N d) (ν : Control P) (t : Set.Icc (0 : ℝ) P.T) (ω : PathSpace P.T) : ℝ :=
  ∑ i, ν.α t ω i
def uP (P : Params N d) (ν : Control P) (t : Set.Icc (0 : ℝ) P.T) (ω : PathSpace P.T) : ℝ :=
  sigmaSq P (ν.β t ω)
noncomputable def wP (P : Params N d) (ν : Control P) (t : Set.Icc (0 : ℝ) P.T)
    (ω : PathSpace P.T) : ℝ :=
  wfun P t (eP P ν t ω)
noncomputable def kcP (P : Params N d) (ν : Control P) (t : Set.Icc (0 : ℝ) P.T)
    (ω : PathSpace P.T) : ℝ :=
  kfun P t (eP P ν t ω) (uP P ν t ω) * c1 P (ν.α t ω)
noncomputable def Dn (P : Params N d) (ξ : PathSpace P.T → ℝ) (ν : Control P)
    (ω : PathSpace P.T) : ℝ :=
  Real.exp (-P.r * (ξ ω +
    (∫ s in (0 : ℝ)..P.T, (P.κ * ω (clampT P s) - costRate P ν (clampT P s) ω))))
section updefs_helpers
theorem updefs_measurable_wfun (P : Params N d) :
    Measurable (fun x : ℝ × ℝ => wfun P x.1 x.2) := by
  unfold wfun
  by_cases hδ : delta P < 0
  · simp only [hδ, true_and]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
      measurable_const
  · simp only [hδ, false_and, if_false]
    exact measurable_const
theorem updefs_measurable_kfun (P : Params N d) :
    Measurable (fun x : ℝ × ℝ × ℝ => kfun P x.1 x.2.1 x.2.2) := by
  unfold kfun
  have hw : Measurable (fun x : ℝ × ℝ × ℝ => wfun P x.1 x.2.1) :=
    (updefs_measurable_wfun P).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
    ((hw.mul (measurable_snd.comp measurable_snd)).div (measurable_fst.comp measurable_snd))
    measurable_const
theorem updefs_measurable_c1 (P : Params N d) : Measurable (fun a : Fin N → ℝ => c1 P a) := by
  unfold c1; fun_prop
theorem updefs_measurable_c2 (P : Params N d) : Measurable (fun b : Fin d → ℝ => c2 P b) := by
  unfold c2; fun_prop
theorem updefs_measurable_sigmaSq (P : Params N d) :
    Measurable (fun b : Fin d → ℝ => sigmaSq P b) := by
  unfold sigmaSq; fun_prop
theorem updefs_measurable_sum : Measurable (fun a : Fin N → ℝ => ∑ i, a i) := by
  fun_prop
theorem updefs_muBar_nonneg (P : Params N d) : 0 ≤ muBar P :=
  Finset.sum_nonneg fun i _ => (P.hμ i).le
theorem updefs_e_le (P : Params N d) {a : Fin N → ℝ} (ha : a ∈ EffA P) :
    0 ≤ ∑ i, a i ∧ ∑ i, a i ≤ muBar P * P.Amax := by
  refine ⟨Finset.sum_nonneg fun i _ => (ha i).1, ?_⟩
  unfold muBar
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (ha i).2
theorem updefs_c1_le (P : Params N d) {a : Fin N → ℝ} (ha : a ∈ EffA P) :
    0 ≤ c1 P a ∧ c1 P a ≤ P.Amax / 2 * ∑ i, a i := by
  unfold c1
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (P.hμ i).le)
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hμ := P.hμ i
    have h1 := (ha i).1
    have h2 := (ha i).2
    have : a i ^ 2 / P.μ i ≤ P.Amax * a i := by
      rw [div_le_iff₀ hμ]; nlinarith
    nlinarith
theorem updefs_sigmaSq_mem (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ EffB P) :
    0 ≤ sigmaSq P b ∧ sigmaSq P b ≤ ∑ j, P.σ j ^ 2 := by
  unfold sigmaSq
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (le_trans P.hε.le (hb j).1),
    Finset.sum_le_sum fun j _ => ?_⟩
  have := (hb j).2
  nlinarith [sq_nonneg (P.σ j)]
theorem updefs_wfun_abs_le (P : Params N d) (s e : ℝ) (hs : s ≤ P.T) :
    |wfun P s e| ≤ max 0 ((P.r + P.p) * e / muBar P) := by
  unfold wfun
  split_ifs with h
  · rw [abs_neg, abs_of_nonneg (le_max_left _ _)]
    refine max_le_max le_rfl ?_
    have : P.p * delta P * (P.T - s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos P.hp.le h.1.le)
        (by linarith)
    linarith
  · simp
end updefs_helpers
noncomputable def Wb (P : Params N d) : ℝ := (P.r + P.p) * P.Amax + P.p * |delta P| * P.T
theorem eP_prog (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T) (eP P ν) := by
  intro i
  exact (updefs_measurable_sum.comp (ν.α_prog i).measurable).stronglyMeasurable
theorem uP_prog (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T) (uP P ν) := by
  intro i
  exact ((updefs_measurable_sigmaSq P).comp (ν.β_prog i).measurable).stronglyMeasurable
theorem wP_prog (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T) (wP P ν) := by
  intro i
  exact ((updefs_measurable_wfun P).comp
    ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      (updefs_measurable_sum.comp (ν.α_prog i).measurable))).stronglyMeasurable
theorem kcP_prog (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T) (kcP P ν) := by
  intro i
  have hα := (ν.α_prog i).measurable
  have hβ := (ν.β_prog i).measurable
  exact (((updefs_measurable_kfun P).comp
    ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      ((updefs_measurable_sum.comp hα).prodMk ((updefs_measurable_sigmaSq P).comp hβ)))).mul
      ((updefs_measurable_c1 P).comp hα)).stronglyMeasurable
theorem eP_mem (P : Params N d) (ν : Control P) (t ω) :
    0 ≤ eP P ν t ω ∧ eP P ν t ω ≤ muBar P * P.Amax := by
  exact updefs_e_le P (ν.α_mem t ω)
theorem uP_mem (P : Params N d) (ν : Control P) (t ω) :
    0 ≤ uP P ν t ω ∧ uP P ν t ω ≤ ∑ j, P.σ j ^ 2 := by
  exact updefs_sigmaSq_mem P (ν.β_mem t ω)
theorem wP_abs_le (P : Params N d) (ν : Control P) (t ω) : |wP P ν t ω| ≤ Wb P := by
  unfold wP Wb
  have hle := updefs_wfun_abs_le P t (eP P ν t ω) t.2.2
  have he := eP_mem P ν t ω
  have hr := P.hr; have hp := P.hp; have hA := P.hAmax
  have h0 : 0 ≤ P.p * |delta P| * P.T := mul_nonneg (mul_nonneg hp.le (abs_nonneg _)) P.hT.le
  refine hle.trans (max_le (by nlinarith) ?_)
  rcases (updefs_muBar_nonneg P).eq_or_lt with hμ | hμ
  · rw [← hμ, div_zero]; nlinarith
  · have : (P.r + P.p) * eP P ν t ω / muBar P ≤ (P.r + P.p) * P.Amax := by
      rw [div_le_iff₀ hμ]; nlinarith
    linarith
theorem kcP_abs_le (P : Params N d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Control P) t ω, |kcP P ν t ω| ≤ C := by
  have hr := P.hr; have hp := P.hp; have hA := P.hAmax
  have hS : 0 ≤ ∑ j, P.σ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨(P.r + P.p) * (∑ j, P.σ j ^ 2) * P.Amax ^ 2 / 2, by positivity, fun ν t ω => ?_⟩
  unfold kcP kfun
  split_ifs with he
  · have hw := updefs_wfun_abs_le P t (eP P ν t ω) t.2.2
    have hem := eP_mem P ν t ω
    have hu := uP_mem P ν t ω
    have hc := updefs_c1_le P (ν.α_mem t ω)
    have hμ : 0 < muBar P := by
      by_contra hcon
      push Not at hcon
      have : muBar P * P.Amax ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon hA.le
      linarith [hem.2]
    have hw' : |wfun P t (eP P ν t ω)| ≤ (P.r + P.p) * eP P ν t ω / muBar P :=
      hw.trans (max_le (by positivity) le_rfl)
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hu.1, abs_of_pos he, abs_of_nonneg hc.1]
    have hc2 : c1 P (ν.α t ω) ≤ P.Amax / 2 * eP P ν t ω := hc.2
    calc |wfun P t (eP P ν t ω)| * uP P ν t ω / eP P ν t ω * c1 P (ν.α t ω)
        ≤ ((P.r + P.p) * eP P ν t ω / muBar P) * (∑ j, P.σ j ^ 2) / eP P ν t ω
            * (P.Amax / 2 * eP P ν t ω) := by
          have := hu.1; have := hu.2; have := hc.1
          gcongr
      _ = (P.r + P.p) * (∑ j, P.σ j ^ 2) * P.Amax / 2 * (eP P ν t ω / muBar P) := by
          field_simp
      _ ≤ (P.r + P.p) * (∑ j, P.σ j ^ 2) * P.Amax / 2 * P.Amax := by
          gcongr
          rw [div_le_iff₀ hμ]; linarith [hem.2]
      _ = _ := by ring
  · simp only [zero_mul, abs_zero]; positivity
section updefs_helpers2
theorem updefs_section (P : Params N d) {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    {u : Set.Icc (0 : ℝ) P.T → PathSpace P.T → β}
    (hu : IsStronglyProgressive (canonFilt P.T) u) (ω : PathSpace P.T) :
    Measurable (fun s : ℝ => u (clampT P s) ω) := by
  have h1 := (hu (termT P)).measurable
  have h3 : Measurable (fun p : Set.Iic (termT P) => u p ω) :=
    h1.comp measurable_prodMk_right
  have h2 : Measurable (fun s : ℝ =>
      (⟨clampT P s, (show clampT P s ≤ termT P from (clampT P s).2.2)⟩ : Set.Iic (termT P))) := by
    refine Measurable.subtype_mk ?_
    exact (continuous_projIcc (h := P.hT.le)).measurable
  exact h3.comp h2
theorem updefs_joint (P : Params N d) {f : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ}
    (hf : IsStronglyProgressive (canonFilt P.T) f) :
    Measurable (fun p : PathSpace P.T × ℝ => f (clampT P p.2) p.1) := by
  have h1 := (hf (termT P)).measurable
  have hle : (Subtype.instMeasurableSpace.prod (canonFilt P.T (termT P)) :
      MeasurableSpace (Set.Iic (termT P) × PathSpace P.T)) ≤ Prod.instMeasurableSpace :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono ((canonFilt P.T).le _))
  have h1' : Measurable (fun p : Set.Iic (termT P) × PathSpace P.T => f p.1 p.2) :=
    h1.mono hle le_rfl
  have h2 : Measurable (fun p : PathSpace P.T × ℝ =>
      ((⟨clampT P p.2, (show clampT P p.2 ≤ termT P from (clampT P p.2).2.2)⟩ :
        Set.Iic (termT P)), p.1)) :=
    (Measurable.subtype_mk ((continuous_projIcc (h := P.hT.le)).measurable.comp measurable_snd)).prodMk
      measurable_fst
  exact h1'.comp h2
theorem updefs_meas_int (P : Params N d) {g : PathSpace P.T × ℝ → ℝ} (hg : Measurable g)
    (a b : ℝ) : Measurable (fun ω => ∫ s in a..b, g (ω, s)) := by
  simp only [intervalIntegral]
  exact ((hg.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc a b))).measurable).sub
    ((hg.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc b a))).measurable)
theorem updefs_meas_eval (P : Params N d) (t : Set.Icc (0 : ℝ) P.T) :
    Measurable (fun ω : PathSpace P.T => ω t) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun t : Set.Icc (0 : ℝ) P.T =>
    MeasurableSpace.comap (fun ω : PathSpace P.T => ω t) inferInstance) t
theorem updefs_joint_eval (P : Params N d) :
    Measurable (fun p : PathSpace P.T × ℝ => p.1 (clampT P p.2)) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (s : ℝ) (ω : PathSpace P.T) => ω (clampT P s))
    (fun ω => ω.continuous.comp (continuous_projIcc (h := P.hT.le))) (fun s => updefs_meas_eval P _)
  exact h.comp measurable_swap
theorem updefs_costRate_prog (P : Params N d) (ν : Control P) :
    IsStronglyProgressive (canonFilt P.T) (costRate P ν) := by
  intro i
  exact (((updefs_measurable_c1 P).comp (ν.α_prog i).measurable).add
    (measurable_const.mul ((updefs_measurable_c2 P).comp (ν.β_prog i).measurable)))
    |>.stronglyMeasurable
theorem updefs_fubini {e : ℝ → ℝ} (he : Measurable e) {B : ℝ} (hB : ∀ s, |e s| ≤ B) {T : ℝ}
    (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, (∫ r in (0 : ℝ)..s, e r) = ∫ s in (0 : ℝ)..T, (T - s) * e s := by
  set μ := volume.restrict (Set.Ioc (0 : ℝ) T)
  let g : ℝ → ℝ → ℝ := fun s r => if r ≤ s then e r else 0
  have hgm : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) (he.comp measurable_snd)
      measurable_const
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have : IsFiniteMeasure μ := by
    show IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)); infer_instance
  have hint : Integrable (Function.uncurry g) (μ.prod μ) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable B (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, g, Real.norm_eq_abs]
    split_ifs
    · exact hB _
    · simpa using hB0
  have hA : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∫ r, g s r ∂μ = ∫ r in (0 : ℝ)..s, e r := by
    intro s hs
    rw [intervalIntegral.integral_of_le hs.1.le]
    have : (fun r => g s r) = (Set.Iic s).indicator e := by
      ext r; simp [g, Set.indicator]
    rw [this, setIntegral_indicator measurableSet_Iic]
    have hset : Set.Ioc 0 T ∩ Set.Iic s = Set.Ioc 0 s := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hs.2⟩, h3⟩
    rw [hset]
  have hB' : ∀ r ∈ Set.Ioc (0 : ℝ) T, ∫ s, g s r ∂μ = (T - r) * e r := by
    intro r hr
    have : (fun s => g s r) = (Set.Ici r).indicator (fun _ => e r) := by
      ext s; simp [g, Set.indicator]
    rw [this, setIntegral_indicator measurableSet_Ici, setIntegral_const]
    have : Set.Ioc 0 T ∩ Set.Ici r = Set.Icc r T := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hr.1 h1, h2⟩, h1⟩
    rw [this, Real.volume_real_Icc, max_eq_left (by linarith [hr.2]), smul_eq_mul]
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  calc ∫ s in Set.Ioc 0 T, (∫ r in (0 : ℝ)..s, e r)
      = ∫ s in Set.Ioc 0 T, ∫ r, g s r ∂μ :=
        setIntegral_congr_fun measurableSet_Ioc (fun s hs => (hA s hs).symm)
    _ = ∫ r in Set.Ioc 0 T, ∫ s, g s r ∂μ := integral_integral_swap hint
    _ = ∫ r in Set.Ioc 0 T, (T - r) * e r := setIntegral_congr_fun measurableSet_Ioc hB'
end updefs_helpers2
theorem measurable_section (P : Params N d) {f : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ}
    (hf : IsStronglyProgressive (canonFilt P.T) f) (ω : PathSpace P.T) :
    Measurable (fun s : ℝ => f (clampT P s) ω) := by
  exact updefs_section P hf ω
theorem measurable_timeIntegral (P : Params N d) {f : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ}
    (hf : IsStronglyProgressive (canonFilt P.T) f) (B : ℝ) (hB : ∀ t ω, |f t ω| ≤ B)
    (a b : ℝ) :
    Measurable (fun ω => ∫ s in a..b, f (clampT P s) ω) := by
  exact updefs_meas_int P (updefs_joint P hf) a b
theorem measurable_Dn (P : Params N d) {ξ : PathSpace P.T → ℝ}
    (hξ : Measurable[canonFilt P.T (termT P)] ξ) (ν : Control P) :
    Measurable (Dn P ξ ν) := by
  have hξ' : Measurable ξ := hξ.mono ((canonFilt P.T).le _) le_rfl
  have hg : Measurable (fun p : PathSpace P.T × ℝ =>
      P.κ * p.1 (clampT P p.2) - costRate P ν (clampT P p.2) p.1) :=
    (measurable_const.mul (updefs_joint_eval P)).sub (updefs_joint P (updefs_costRate_prog P ν))
  unfold Dn
  exact Real.measurable_exp.comp (measurable_const.mul (hξ'.add (updefs_meas_int P hg 0 P.T)))
theorem ae_M0 (P : Params N d) {ν : Control P} {Q : Measure (PathSpace P.T)}
    (h : IsAdmissible P ν Q) : ∀ᵐ ω ∂Q, (mdOf P ν Q h).M (mdOf P ν Q h).t0 ω = 0 := by
  filter_upwards [h.2.1] with ω hω
  show driftCompensated P ν (initT P) ω = 0
  unfold driftCompensated
  rw [show ((initT P : Set.Icc (0 : ℝ) P.T) : ℝ) = 0 from rfl, intervalIntegral.integral_same,
    hω]
  ring
theorem int_X_eq (P : Params N d) (ν : Control P) {Q : Measure (PathSpace P.T)}
    (h : IsAdmissible P ν Q) (ω : PathSpace P.T) :
    ∫ s in (0 : ℝ)..P.T, ω (clampT P s) =
      P.T * P.X0 - (∫ s in (0 : ℝ)..P.T, (P.T - s) * eP P ν (clampT P s) ω)
        + (∫ s in (0 : ℝ)..P.T,
            ((mdOf P ν Q h).M ((mdOf P ν Q h).pr s) ω - (mdOf P ν Q h).M (mdOf P ν Q h).t0 ω))
        + P.T * (mdOf P ν Q h).M (mdOf P ν Q h).t0 ω := by
  set e : ℝ → ℝ := fun s => eP P ν (clampT P s) ω with he_def
  have hem : Measurable e := updefs_section P (eP_prog P ν) ω
  have heb : ∀ s, |e s| ≤ muBar P * P.Amax := fun s => by
    have := eP_mem P ν (clampT P s) ω
    rw [abs_of_nonneg this.1]; exact this.2
  have hT := P.hT.le
  set m0 := (mdOf P ν Q h).M (mdOf P ν Q h).t0 ω
  have hie : ∀ a b, IntervalIntegrable e volume a b := fun a b =>
    (intervalIntegrable_const (c := muBar P * P.Amax)).mono_fun hem.aestronglyMeasurable
      (ae_of_all _ fun s => by
        simp only [Real.norm_eq_abs]
        exact (heb s).trans (le_abs_self _))
  have hFc : Continuous (fun s => ∫ r in (0 : ℝ)..s, e r) :=
    intervalIntegral.continuous_primitive hie 0
  have hωc : Continuous (fun s => ω (clampT P s)) :=
    ω.continuous.comp (continuous_projIcc (h := P.hT.le))
  have hM : Set.EqOn (fun s => (mdOf P ν Q h).M ((mdOf P ν Q h).pr s) ω - m0)
      (fun s => ω (clampT P s) - P.X0 + (∫ r in (0 : ℝ)..s, e r) - m0) (Set.uIcc 0 P.T) := by
    intro s hs
    rw [Set.uIcc_of_le hT] at hs
    show driftCompensated P ν (clampT P s) ω - m0 = _
    unfold driftCompensated
    have : ((clampT P s : Set.Icc (0 : ℝ) P.T) : ℝ) = s := by
      simp [clampT, Set.projIcc_of_mem _ hs]
    rw [this]
    rfl
  rw [intervalIntegral.integral_congr hM]
  have e1 : ∫ s in (0 : ℝ)..P.T, (ω (clampT P s) - P.X0 + (∫ r in (0 : ℝ)..s, e r) - m0)
      = (∫ s in (0 : ℝ)..P.T, ω (clampT P s)) - P.T * P.X0
        + (∫ s in (0 : ℝ)..P.T, ∫ r in (0 : ℝ)..s, e r) - P.T * m0 := by
    rw [intervalIntegral.integral_sub
        (((hωc.intervalIntegrable _ _).sub intervalIntegrable_const).add
          (hFc.intervalIntegrable _ _)) intervalIntegrable_const,
      intervalIntegral.integral_add ((hωc.intervalIntegrable _ _).sub intervalIntegrable_const)
        (hFc.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hωc.intervalIntegrable _ _) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [e1, updefs_fubini hem heb hT]
  ring
end DRX
end DemandResponse.SecondBest


