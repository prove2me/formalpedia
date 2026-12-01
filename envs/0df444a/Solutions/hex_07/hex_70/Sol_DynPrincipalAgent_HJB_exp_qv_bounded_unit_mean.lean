-- Prove2me | solution 1 for DynPrincipalAgent.HJB.exp_qv_bounded_unit_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:29:22.168795+00:00
-- url     : https://prove2.me/submissions/3ce88ecb-6871-4c20-915f-00a9a0335f09

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
import Theorems.hex_a0.hex_c1.Thm_Peng1990_SMP_simple_isometry
import Theorems.hex_bf.hex_d2.Thm_Peng1990_SMP_simple_integral_memLp
import Theorems.hex_e6.hex_96.Thm_DynPrincipalAgent_HJB_simple_exp_martingale
import Theorems.hex_1a.hex_09.Thm_Peng1990_SMP_simple_add
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_1a.hex_53.Thm_Peng1990_SMP_simple_dense
import Theorems.hex_65.hex_75.Thm_Peng1990_SMP_ito_exists
import Theorems.hex_7d.hex_9d.Thm_Peng1990_SMP_ito_add
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_d9.hex_b6.Thm_Peng1990_SMP_ito_isometry
import Theorems.hex_83.hex_c2.Thm_Peng1990_SMP_ito_memLp

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace ZeroJ

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The one-dimensional Brownian motion of a setting, as a `Fin 1`-dimensional standard one. -/
lemma stdBrownian (S : Setting Ω) :
    IsStdBrownian S.P (fun s ω (_ : Fin 1) => S.B s ω) := by
  have := S.isProb
  refine ⟨fun s => measurable_pi_lambda _ fun _ => S.meas s, fun _ => S.brownian, ?_⟩
  exact iIndepFun.of_subsingleton

lemma filt_le (S : Setting Ω) (t : ℝ≥0) (s : ℝ≥0) :
    S.filt t s ≤ brownianFiltration (stdBrownian S) s := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t j) inferInstance) ≤
    (⨆ j ≤ s, MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B j ω) inferInstance)
  have hB : ∀ k ≤ s, Measurable[⨆ j ≤ s, MeasurableSpace.comap
      (fun ω (_ : Fin 1) => S.B j ω) inferInstance] (S.B k) := by
    intro k hk
    have h1 : Measurable[MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B k ω) inferInstance]
        (fun ω (_ : Fin 1) => S.B k ω) := comap_measurable _
    have h2 := (measurable_pi_apply (0 : Fin 1)).comp h1
    exact h2.mono (le_iSup₂_of_le k hk le_rfl) le_rfl
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  by_cases hts : t ≤ s
  · have : S.shiftB t j = fun ω => S.B (max j t) ω - S.B t ω := rfl
    rw [this]
    exact (hB _ (max_le hj hts)).sub (hB _ hts)
  · have hjt : max j t = t := max_eq_right (le_trans hj (le_of_lt (not_le.1 hts)))
    have : S.shiftB t j = fun _ => 0 := by
      funext ω; simp [Setting.shiftB, hjt]
    rw [this]; exact measurable_const

lemma isStronglyProgressive_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) : IsStronglyProgressive 𝓖 u := by
  intro i
  refine (hu i).mono ?_
  exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (h i))

/-- Transfer a simple integrand to a larger filtration. -/
def liftSI {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {P : Measure Ω} {T : ℝ≥0}
    (H : SimpleIntegrand 𝓕 P T) : SimpleIntegrand 𝓖 P T where
  r := H.r
  t := H.t
  mono := H.mono
  start := H.start
  finish := H.finish
  ξ := H.ξ
  meas := fun i => (H.meas i).mono (h _)
  sq := H.sq

lemma isItoIntegral_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) {P : Measure Ω} {T : ℝ≥0}
    {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) : IsItoIntegral 𝓖 P T W H J := by
  obtain ⟨⟨hp, hl⟩, ha, Hs, h1, h2⟩ := hJ
  exact ⟨⟨isStronglyProgressive_mono h hp, hl⟩, fun i => (ha i).mono (h i),
    fun m => liftSI h (Hs m), h1, h2⟩

theorem itoIntegral_zero_ae (S : Setting Ω) (t T : ℝ≥0)
    (J : ℝ≥0 → Ω → ℝ) (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun _ _ => 0) J)
    (hc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Set.Icc t T)) :
    ∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ T → J s ω = 0 := by
  have := S.isProb
  have hB := stdBrownian S
  have hJ' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) (fun _ _ => 0) J :=
    isItoIntegral_mono (fun s => filt_le S t s) hJ
  have hpt : ∀ u ≤ T, J u =ᵐ[S.P] fun _ => 0 :=
    ito_unique_ae (j := 0) hB hJ' ito_zero (Filter.Eventually.of_forall fun _ => rfl)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hD : ∀ᵐ ω ∂S.P, ∀ d ∈ D ∩ Set.Iic T, J d ω = 0 := by
    rw [ae_ball_iff (hDc.mono inter_subset_left)]
    intro d hd
    exact hpt d hd.2
  by_cases htT : t ≤ T
  swap
  · exact Filter.Eventually.of_forall fun ω s hts hsT => absurd (le_trans hts hsT) htT
  filter_upwards [hD, hc, hpt t htT] with ω hω hcω htω
  intro s hts hsT
  rcases eq_or_lt_of_le htT with hEq | hlt
  · have : s = t := le_antisymm (hEq ▸ hsT) hts
    rw [this]; exact htω
  · have hEqOn : EqOn (fun s => J s ω) (fun _ => (0:ℝ)) (Icc t T) := by
      refine Set.EqOn.of_subset_closure (s := Ioo t T ∩ D) ?_ hcω continuousOn_const
        (fun d hd => Ioo_subset_Icc_self hd.1) ?_
      · intro d hd
        exact hω d ⟨hd.2, le_of_lt hd.1.2⟩
      · rw [← closure_Ioo (ne_of_lt hlt)]
        calc closure (Ioo t T) ⊆ closure (closure (Ioo t T ∩ D)) :=
              closure_mono (hDd.open_subset_closure_inter isOpen_Ioo)
          _ = closure (Ioo t T ∩ D) := closure_closure
    exact hEqOn ⟨hts, hsT⟩

end ZeroJ
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K1b

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}

/-- Clamp to `[-N, N]`. -/
def clamp (N x : ℝ) : ℝ := max (-N) (min N x)

lemma clamp_abs {N x : ℝ} (hN : 0 ≤ N) : |clamp N x| ≤ N := by
  unfold clamp; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clamp_zero {N : ℝ} (hN : 0 ≤ N) : clamp N 0 = 0 := by
  unfold clamp; rw [min_eq_right hN, max_eq_right (by linarith)]

lemma clamp_sub_le {N x y : ℝ} (hy : |y| ≤ N) : |clamp N x - y| ≤ |x - y| := by
  have hy' := abs_le.1 hy
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  unfold clamp
  rw [abs_le]
  rcases le_total x N with hx1 | hx1
  · rw [min_eq_right hx1]
    rcases le_total (-N) x with hx2 | hx2
    · rw [max_eq_right hx2]; constructor <;> linarith
    · rw [max_eq_left hx2]; constructor <;> linarith
  · rw [min_eq_left hx1, max_eq_right (by linarith)]; constructor <;> linarith

lemma clamp_continuous (N : ℝ) : Continuous (clamp N) := by
  unfold clamp; fun_prop

lemma clamp_sq_le {N x : ℝ} (hN : 0 ≤ N) : (clamp N x) ^ 2 ≤ N ^ 2 := by
  have := clamp_abs (x := x) hN
  calc (clamp N x) ^ 2 = |clamp N x| ^ 2 := (sq_abs _).symm
    _ ≤ N ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2

/-- Truncation of a simple integrand at level `N`. -/
noncomputable def clampSI [IsFiniteMeasure P] (H : SimpleIntegrand 𝓕 P T) (N : ℝ) (hN : 0 ≤ N) :
    SimpleIntegrand 𝓕 P T where
  r := H.r
  t := H.t
  mono := H.mono
  start := H.start
  finish := H.finish
  ξ := fun i ω => clamp N (H.ξ i ω)
  meas := fun i => (clamp_continuous N).comp_stronglyMeasurable (H.meas i)
  sq := fun i => by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_ : _ ≤ ∫⁻ _, ENNReal.ofReal (N ^ 2) ∂P) ?_
    · rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      exact ENNReal.ofReal_le_ofReal (clamp_sq_le hN)
    · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Scaling of a simple integrand. -/
noncomputable def scaleSI (H : SimpleIntegrand 𝓕 P T) (c : ℝ) : SimpleIntegrand 𝓕 P T where
  r := H.r
  t := H.t
  mono := H.mono
  start := H.start
  finish := H.finish
  ξ := fun i ω => c * H.ξ i ω
  meas := fun i => (H.meas i).const_mul c
  sq := fun i => by
    have : ∀ ω, ‖c * H.ξ i ω‖ₑ ^ 2 = ‖c‖ₑ ^ 2 * ‖H.ξ i ω‖ₑ ^ 2 := fun ω => by
      rw [enorm_mul, mul_pow]
    simp_rw [this]
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_lt_top (by simp) (H.sq i)

lemma active_unique (H : SimpleIntegrand 𝓕 P T) {s : ℝ≥0} {i j : Fin H.r}
    (hi : H.t i.castSucc < s ∧ s ≤ H.t i.succ) (hj : H.t j.castSucc < s ∧ s ≤ H.t j.succ) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : H.t i.succ ≤ H.t j.castSucc := H.mono (by simp [Fin.le_def]; omega)
    exact absurd (lt_of_lt_of_le hj.1 hi.2) (not_lt.2 this)
  · have : H.t j.succ ≤ H.t i.castSucc := H.mono (by simp [Fin.le_def]; omega)
    exact absurd (lt_of_lt_of_le hi.1 hj.2) (not_lt.2 this)

lemma sum_ite_map (H : SimpleIntegrand 𝓕 P T) (s : ℝ≥0) (x : Fin H.r → ℝ) (f : ℝ → ℝ)
    (hf : f 0 = 0) :
    (∑ i : Fin H.r, if H.t i.castSucc < s ∧ s ≤ H.t i.succ then f (x i) else 0) =
      f (∑ i : Fin H.r, if H.t i.castSucc < s ∧ s ≤ H.t i.succ then x i else 0) := by
  by_cases h : ∃ i : Fin H.r, H.t i.castSucc < s ∧ s ≤ H.t i.succ
  · obtain ⟨i, hi⟩ := h
    have hu : ∀ j, j ≠ i → ¬ (H.t j.castSucc < s ∧ s ≤ H.t j.succ) :=
      fun j hj hj' => hj (active_unique H hj' hi)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hu j hj]) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [hu j hj]) (by simp)]
    simp [hi]
  · push_neg at h
    have h1 : ∀ i : Fin H.r, ¬ (H.t i.castSucc < s ∧ s ≤ H.t i.succ) :=
      fun i hi => absurd hi.2 (not_le.2 (h i hi.1))
    simp [h1, hf]

lemma eval_clamp [IsFiniteMeasure P] (H : SimpleIntegrand 𝓕 P T) (N : ℝ) (hN : 0 ≤ N)
    (s : ℝ≥0) (ω : Ω) : (clampSI H N hN).eval s ω = clamp N (H.eval s ω) :=
  sum_ite_map H s (fun i => H.ξ i ω) (clamp N) (clamp_zero hN)

lemma eval_scale (H : SimpleIntegrand 𝓕 P T) (c : ℝ) (s : ℝ≥0) (ω : Ω) :
    (scaleSI H c).eval s ω = c * H.eval s ω := by
  show (∑ i : Fin H.r, if H.t i.castSucc < s ∧ s ≤ H.t i.succ then c * H.ξ i ω else 0) =
    c * ∑ i : Fin H.r, if H.t i.castSucc < s ∧ s ≤ H.t i.succ then H.ξ i ω else 0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma integral_scale (H : SimpleIntegrand 𝓕 P T) (c : ℝ) (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    (scaleSI H c).integral W u ω = c * H.integral W u ω := by
  show (∑ i : Fin H.r, c * H.ξ i ω * (W (min (H.t i.succ) u) ω - W (min (H.t i.castSucc) u) ω)) =
    c * ∑ i : Fin H.r, H.ξ i ω * (W (min (H.t i.succ) u) ω - W (min (H.t i.castSucc) u) ω)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma setIntegral_Ioc_indicator {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ r in Icc (0:ℝ) T, (Ioc a b).indicator (fun _ => c) r = c * (b - a) := by
  have hsub : Ioc a b ∩ Icc (0:ℝ) T = Ioc a b :=
    Set.inter_eq_left.2 (fun r (hr : r ∈ Ioc a b) =>
      (⟨le_trans ha hr.1.le, le_trans hr.2 hb⟩ : r ∈ Icc (0:ℝ) T))
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- `∫₀ᵀ H² dt = Σ ξᵢ² (tᵢ₊₁ − tᵢ)` for a simple integrand. -/
lemma integral_eval_sq (H : SimpleIntegrand 𝓕 P T) (ω : Ω) :
    ∫ r in Icc (0:ℝ) T, (H.eval r.toNNReal ω) ^ 2 =
      ∑ i : Fin H.r, (H.ξ i ω) ^ 2 * ((H.t i.succ - H.t i.castSucc : ℝ≥0) : ℝ) := by
  have htT : ∀ i : Fin (H.r + 1), H.t i ≤ T :=
    fun i => le_trans (H.mono (Fin.le_last i)) (le_of_eq H.finish)
  have hpt : ∀ r ∈ Icc (0:ℝ) T, (H.eval r.toNNReal ω) ^ 2 = ∑ i : Fin H.r,
      (Ioc (H.t i.castSucc : ℝ) (H.t i.succ)).indicator (fun _ => (H.ξ i ω) ^ 2) r := by
    intro r hr
    have h := sum_ite_map H r.toNNReal (fun i => H.ξ i ω) (fun x => x ^ 2) (by simp)
    simp only [SimpleIntegrand.eval]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : (H.t i.castSucc < r.toNNReal ∧ r.toNNReal ≤ H.t i.succ) ↔
        r ∈ Ioc (H.t i.castSucc : ℝ) (H.t i.succ) := by
      rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]
    by_cases hc : r ∈ Ioc (H.t i.castSucc : ℝ) (H.t i.succ)
    · simp [hiff.2 hc, hc]
    · simp [show ¬ (H.t i.castSucc < r.toNNReal ∧ r.toNNReal ≤ H.t i.succ) from
        fun h => hc (hiff.1 h), hc]
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_Ioc_indicator (NNReal.coe_nonneg _)
      (by exact_mod_cast H.mono (Fin.castSucc_le_succ i)) (by exact_mod_cast htT _),
      NNReal.coe_sub (H.mono (Fin.castSucc_le_succ i))]
  · intro i _
    exact (continuous_const.integrableOn_Icc).indicator measurableSet_Ioc

lemma eval_meas_path (H : SimpleIntegrand 𝓕 P T) (ω : Ω) :
    Measurable fun r : ℝ => H.eval r.toNNReal ω := by
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt (f := fun _ : ℝ => H.t i.castSucc) (g := fun r : ℝ => r.toNNReal)
    measurable_const measurable_real_toNNReal).inter
    (measurableSet_le (f := fun r : ℝ => r.toNNReal) (g := fun _ : ℝ => H.t i.succ)
      measurable_real_toNNReal measurable_const)

lemma eval_bdd (H : SimpleIntegrand 𝓕 P T) (s : ℝ≥0) (ω : Ω) :
    |H.eval s ω| ≤ ∑ i : Fin H.r, |H.ξ i ω| := by
  unfold SimpleIntegrand.eval
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp

lemma eval_sq_integrableOn (H : SimpleIntegrand 𝓕 P T) (ω : Ω) (u : ℝ) :
    IntegrableOn (fun r : ℝ => (H.eval r.toNNReal ω) ^ 2) (Icc 0 u) := by
  refine Measure.integrableOn_of_bounded (M := (∑ i : Fin H.r, |H.ξ i ω|) ^ 2)
    (by simp [Real.volume_Icc]) ((eval_meas_path H ω).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (eval_bdd H _ ω) 2

lemma lint_eval_sq (H : SimpleIntegrand 𝓕 P T) (ω : Ω) (u : ℝ) :
    ∫⁻ r in Icc (0:ℝ) u, ‖H.eval r.toNNReal ω‖ₑ ^ 2 =
      ENNReal.ofReal (∫ r in Icc (0:ℝ) u, (H.eval r.toNNReal ω) ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (eval_sq_integrableOn H ω u)
    (Filter.Eventually.of_forall fun r => sq_nonneg _)]
  refine lintegral_congr fun r => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Itô isometry for simple integrands, lintegral form (inequality). -/
lemma iso_le {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0)
    (K : SimpleIntegrand (S.filt t) S.P T) {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖K.integral S.B u ω‖ₑ ^ 2 ∂S.P ≤
      ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖K.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
  have := S.isProb
  have hB := ZeroJ.stdBrownian S
  set K' := ZeroJ.liftSI (fun s => ZeroJ.filt_le S t s) K
  have h1 := Peng1990.SMP.simple_isometry hB K' K' 0 0 hu
  have hm : MemLp (K.integral S.B u) 2 S.P := Peng1990.SMP.simple_integral_memLp hB K' 0 u
  simp only [if_true] at h1
  have hKi : ∀ ω, K'.integral (fun s ω => S.B s ω) u ω = K.integral S.B u ω := fun ω => rfl
  have hKe : ∀ s ω, K'.eval s ω = K.eval s ω := fun s ω => rfl
  simp only [hKi, hKe] at h1
  have hL : ∫⁻ ω, ‖K.integral S.B u ω‖ₑ ^ 2 ∂S.P =
      ENNReal.ofReal (∫ ω, K.integral S.B u ω * K.integral S.B u ω ∂S.P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa [sq] using hm.integrable_sq)
      (Filter.Eventually.of_forall fun ω => mul_self_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  rw [hL, h1]
  simp_rw [lint_eval_sq K _ u, sq]
  by_cases hint : Integrable (fun ω => ∫ r in Icc (0:ℝ) u, K.eval r.toNNReal ω * K.eval r.toNNReal ω)
    S.P
  · rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω =>
      setIntegral_nonneg measurableSet_Icc fun r _ => mul_self_nonneg _)]
  · rw [integral_undef hint]; simp

section Conv
variable {μ : Measure Ω}

lemma ae_tendsto_of_summable {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ k, AEMeasurable (f k) μ)
    (h : ∑' k, ∫⁻ ω, f k ω ∂μ ≠ ⊤) : ∀ᵐ ω ∂μ, Tendsto (fun k => f k ω) atTop (𝓝 0) := by
  rw [← lintegral_tsum hf] at h
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hf) h] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

lemma extract_summable {s : ℕ → ℝ≥0∞} (hs : Tendsto s atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∑' k, s (φ k) ≠ ⊤ := by
  have h : ∀ n, ∀ᶠ k in atTop, s k ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n =>
    (ENNReal.tendsto_nhds_zero.1 hs) _ (ENNReal.pow_pos (by simp) n)
  obtain ⟨φ, hφ, hφs⟩ := extraction_forall_of_eventually h
  refine ⟨φ, hφ, ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hφs)⟩
  rw [ENNReal.tsum_geometric]
  simp

lemma le_min_add_sq (x M : ℝ≥0∞) (hM0 : M ≠ 0) (hMt : M ≠ ⊤) : x ≤ min x M + x ^ 2 / M := by
  rcases le_total x M with h | h
  · rw [min_eq_left h]; exact le_self_add
  · refine le_trans ?_ le_add_self
    rw [sq, mul_div_assoc]
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * (x / M) := by
        gcongr
        rw [ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hMt), one_mul]; exact h

/-- Unit mean passes to a.e. limits under an `L²` bound. -/
lemma lint_eq_one_of_L2 [IsFiniteMeasure μ] {E : ℕ → Ω → ℝ≥0∞} {e : Ω → ℝ≥0∞}
    (hEm : ∀ k, Measurable (E k)) (h1 : ∀ k, ∫⁻ ω, E k ω ∂μ = 1) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h2 : ∀ k, ∫⁻ ω, E k ω ^ 2 ∂μ ≤ C) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => E k ω) atTop (𝓝 (e ω))) :
    ∫⁻ ω, e ω ∂μ = 1 := by
  apply le_antisymm
  · calc ∫⁻ ω, e ω ∂μ = ∫⁻ ω, liminf (fun k => E k ω) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact hω.liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ ω, E k ω ∂μ) atTop :=
          lintegral_liminf_le' fun k => (hEm k).aemeasurable
      _ = 1 := by simp [h1]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    -- choose a truncation level M with C / M ≤ ε
    set M : ℝ≥0∞ := C / ε + 1 with hMdef
    have hM0 : M ≠ 0 := by simp [hMdef]
    have hMt : M ≠ ⊤ := by
      simp only [hMdef, ne_eq, ENNReal.add_eq_top, ENNReal.one_ne_top, or_false]
      exact ENNReal.div_ne_top hC (by simpa using hε.ne')
    have hCM : C / M ≤ ε := by
      rw [ENNReal.div_le_iff hM0 hMt]
      calc C = C / ε * ε := (ENNReal.div_mul_cancel (by simpa using hε.ne') ENNReal.coe_ne_top).symm
        _ ≤ ε * M := by rw [mul_comm]; gcongr; exact le_self_add
    have hk : ∀ k, 1 ≤ ∫⁻ ω, min (E k ω) M ∂μ + ε := by
      intro k
      calc 1 = ∫⁻ ω, E k ω ∂μ := (h1 k).symm
        _ ≤ ∫⁻ ω, (min (E k ω) M + E k ω ^ 2 / M) ∂μ :=
            lintegral_mono fun ω => le_min_add_sq _ _ hM0 hMt
        _ = ∫⁻ ω, min (E k ω) M ∂μ + ∫⁻ ω, E k ω ^ 2 / M ∂μ :=
            lintegral_add_left ((hEm k).min measurable_const) _
        _ ≤ ∫⁻ ω, min (E k ω) M ∂μ + ε := by
            gcongr
            simp_rw [div_eq_mul_inv]
            rw [lintegral_mul_const _ ((hEm k).pow_const 2)]
            calc (∫⁻ ω, E k ω ^ 2 ∂μ) * M⁻¹ ≤ C * M⁻¹ := by gcongr; exact h2 k
              _ = C / M := (div_eq_mul_inv _ _).symm
              _ ≤ ε := hCM
    have hdct : Tendsto (fun k => ∫⁻ ω, min (E k ω) M ∂μ) atTop (𝓝 (∫⁻ ω, min (e ω) M ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence' (fun _ => M)
        (fun k => ((hEm k).min measurable_const).aemeasurable)
        (fun k => Filter.Eventually.of_forall fun ω => min_le_right _ _)
        (by rw [lintegral_const]; exact ENNReal.mul_ne_top hMt (measure_ne_top _ _)) ?_
      filter_upwards [hlim] with ω hω
      exact hω.min tendsto_const_nhds
    have hlim1 : 1 ≤ ∫⁻ ω, min (e ω) M ∂μ + ε :=
      ge_of_tendsto (hdct.add tendsto_const_nhds) (Filter.Eventually.of_forall hk)
    calc (1 : ℝ≥0∞) ≤ ∫⁻ ω, min (e ω) M ∂μ + ε := hlim1
      _ ≤ ∫⁻ ω, e ω ∂μ + ε := by gcongr; exact min_le_left _ _

end Conv

lemma enorm_add_sq_le (x y : ℝ) : ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  simp only [Real.enorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_abs, sq_abs]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - y)])

lemma tendsto_of_enorm_sq {x : ℕ → ℝ} {y : ℝ}
    (h : Tendsto (fun k => ‖x k - y‖ₑ ^ 2) atTop (𝓝 0)) : Tendsto x atTop (𝓝 y) := by
  have h1 : Tendsto (fun k => ‖x k - y‖ₑ) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto 0 |>.comp h
    simp only [Function.comp_def] at this
    convert this using 2 with k
    · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    · simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simpa [Function.comp_def, toReal_enorm] using this

/-- `L²` convergence of uniformly bounded paths gives convergence of the integrals of squares. -/
lemma int_sq_tendsto {a b : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {N : ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) (volume.restrict (Icc a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hfb : ∀ k, ∀ r ∈ Icc a b, |f k r| ≤ N) (hgb : ∀ r ∈ Icc a b, |g r| ≤ N)
    (h : Tendsto (fun k => ∫⁻ r in Icc a b, ‖f k r - g r‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ r in Icc a b, (f k r) ^ 2) atTop (𝓝 (∫ r in Icc a b, (g r) ^ 2)) := by
  have hfin : volume (Icc a b) ≠ ⊤ := by simp [Real.volume_Icc]
  have hN : ∀ r ∈ Icc a b, 0 ≤ N := fun r hr => le_trans (abs_nonneg _) (hgb r hr)
  have hgi : IntegrableOn (fun r => (g r) ^ 2) (Icc a b) :=
    Integrable.of_bound (hg.pow 2) (N ^ 2)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun r hr => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb r hr) 2))
  have hfi : ∀ k, IntegrableOn (fun r => (f k r) ^ 2) (Icc a b) := fun k =>
    Integrable.of_bound ((hf k).pow 2) (N ^ 2)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun r hr => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfb k r hr) 2))
  refine tendsto_integral_of_L1 _ hgi.aestronglyMeasurable (Filter.Eventually.of_forall hfi) ?_
  -- `∫ |f² − g²| ≤ 2N ∫ |f − g|`, and `∫ |f − g| → 0`
  have hL1 : Tendsto (fun k => ∫⁻ r in Icc a b, ‖f k r - g r‖ₑ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hεt : ε = ⊤
    · exact Filter.Eventually.of_forall fun _ => by simp [hεt]
    set V := volume (Icc a b) + 1 with hV
    have hV0 : V ≠ 0 := by simp [hV]
    have hVt : V ≠ ⊤ := by simp [hV, hfin]
    set δ : ℝ≥0∞ := ε / 2 / V with hδ
    have hδ0 : δ ≠ 0 := (ENNReal.div_pos (ENNReal.div_pos hε.ne' (by simp)).ne' hVt).ne'
    have hδt : δ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.div_ne_top hεt two_ne_zero) hV0
    have hev := (ENNReal.tendsto_nhds_zero.1 h) (δ * (ε / 2))
      (ENNReal.mul_pos hδ0 (ENNReal.div_pos hε.ne' (by simp)).ne')
    filter_upwards [hev] with k hk
    calc ∫⁻ r in Icc a b, ‖f k r - g r‖ₑ
        ≤ ∫⁻ r in Icc a b, (δ + ‖f k r - g r‖ₑ ^ 2 / δ) := by
          refine lintegral_mono fun r => ?_
          rcases le_total ‖f k r - g r‖ₑ δ with h1 | h1
          · exact le_trans h1 le_self_add
          · refine le_trans ?_ le_add_self
            rw [sq, mul_div_assoc]
            calc ‖f k r - g r‖ₑ = ‖f k r - g r‖ₑ * 1 := (mul_one _).symm
              _ ≤ ‖f k r - g r‖ₑ * (‖f k r - g r‖ₑ / δ) := by
                gcongr
                rw [ENNReal.le_div_iff_mul_le (Or.inl hδ0) (Or.inl hδt), one_mul]; exact h1
      _ ≤ δ * volume (Icc a b) + (∫⁻ r in Icc a b, ‖f k r - g r‖ₑ ^ 2) / δ := by
          rw [lintegral_add_right' _ ?_, setLIntegral_const]
          · simp_rw [div_eq_mul_inv]
            rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hδ0)]
          · exact ((((hf k).sub hg).aemeasurable.enorm).pow_const 2).div_const _
      _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add ?_ ?_
          · calc δ * volume (Icc a b) ≤ δ * V := by gcongr; exact le_self_add
              _ = ε / 2 := ENNReal.div_mul_cancel hV0 hVt
          · rw [ENNReal.div_le_iff hδ0 hδt, mul_comm]; exact hk
      _ = ε := ENNReal.add_halves ε
  have h2N : Tendsto (fun k => ENNReal.ofReal (2 * N) * ∫⁻ r in Icc a b, ‖f k r - g r‖ₑ) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hL1 (Or.inr (ENNReal.ofReal_ne_top (r := 2 * N)))
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2N (fun _ => bot_le)
    fun k => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by
    linarith [hN r hr])]
  apply ENNReal.ofReal_le_ofReal
  rw [show (f k r) ^ 2 - (g r) ^ 2 = (f k r - g r) * (f k r + g r) by ring, abs_mul]
  have := abs_add_le (f k r) (g r)
  have := hfb k r hr
  have := hgb r hr
  nlinarith [abs_nonneg (f k r - g r)]

/-- Joint measurability of a progressive process, read on real times in `[0, T]`. -/
lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)


lemma eval_joint (H : SimpleIntegrand 𝓕 P T) :
    Measurable (fun p : ℝ × Ω => H.eval p.1.toNNReal p.2) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ?_ ((H.meas i).measurable.mono (𝓕.le _) le_rfl |>.comp measurable_snd)
    measurable_const
  exact (measurableSet_lt (f := fun _ : ℝ × Ω => H.t i.castSucc)
    (g := fun p : ℝ × Ω => p.1.toNNReal) measurable_const
    (measurable_real_toNNReal.comp measurable_fst)).inter
    (measurableSet_le (f := fun p : ℝ × Ω => p.1.toNNReal) (g := fun _ : ℝ × Ω => H.t i.succ)
      (measurable_real_toNNReal.comp measurable_fst) measurable_const)

lemma integral_meas (H : SimpleIntegrand 𝓕 P T) {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s, Measurable (W s))
    (u : ℝ≥0) : Measurable (H.integral W u) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((H.meas i).measurable.mono (𝓕.le _) le_rfl).mul ((hW _).sub (hW _))

lemma xi_meas (H : SimpleIntegrand 𝓕 P T) (i : Fin H.r) : Measurable (H.ξ i) :=
  (H.meas i).measurable.mono (𝓕.le _) le_rfl

lemma filt_le_past {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t s : ℝ≥0) :
    S.filt t s ≤ MeasurableSpace.comap (fun ω (r : Set.Iic s) => S.B r ω) MeasurableSpace.pi := by
  refine le_trans (ZeroJ.filt_le S t s) ?_
  show (⨆ j ≤ s, MeasurableSpace.comap (fun ω (_ : Fin 1) => S.B j ω) inferInstance) ≤ _
  refine iSup₂_le fun j hj => Measurable.comap_le ?_
  exact @measurable_pi_lambda Ω (Fin 1) (fun _ => ℝ)
    (MeasurableSpace.comap (fun ω (r : Set.Iic s) => S.B r ω) MeasurableSpace.pi) _ _
    (fun _ => (measurable_pi_apply (⟨j, hj⟩ : Set.Iic s)).comp
      (comap_measurable (fun ω (r : Set.Iic s) => S.B r ω)))

lemma meas_err (H : SimpleIntegrand 𝓕 P T) {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G) :
    Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2) := by
  have hj : Measurable (fun p : ℝ × Ω => ‖H.eval p.1.toNNReal p.2 - G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
    ((eval_joint H).sub (prog_joint hG T).measurable).enorm.pow_const 2
  have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
  convert this using 1
  funext ω
  refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  simp only [min_toNNReal hr.2]

lemma meas_diff (H H' : SimpleIntegrand 𝓕 P T) :
    Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - H'.eval r.toNNReal ω‖ₑ ^ 2) := by
  have hj : Measurable (fun p : ℝ × Ω => ‖H.eval p.1.toNNReal p.2 - H'.eval p.1.toNNReal p.2‖ₑ ^ 2) :=
    ((eval_joint H).sub (eval_joint H')).enorm.pow_const 2
  exact hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))

theorem exp_bdd {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (β I : ℝ≥0 → Ω → ℝ) (N : ℝ) (hβ : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω, |β r ω| ≤ N)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P = 1 := by
  have := S.isProb
  set P := S.P
  set N₀ := max N 0 with hN₀def
  have hN₀ : 0 ≤ N₀ := le_max_right _ _
  set G := startAt t β with hGdef
  have hG : ∀ s : ℝ≥0, s ≤ T → ∀ ω, |G s ω| ≤ N₀ := by
    intro s hs ω
    simp only [hGdef, startAt]
    split_ifs with h
    · exact le_trans (hβ s h hs ω) (le_max_left _ _)
    · simpa using hN₀
  have hGr : ∀ r ∈ Icc (0:ℝ) T, ∀ ω, |G r.toNNReal ω| ≤ N₀ :=
    fun r hr ω => hG _ (Real.toNNReal_le_iff_le_coe.2 hr.2) ω
  obtain ⟨⟨hGp, -⟩, hIa, Hs, hev, hint⟩ := hI
  have hIm : ∀ u, Measurable (I u) := fun u => ((hIa u).mono ((S.filt t).le u)).measurable
  set H' : ℕ → SimpleIntegrand (S.filt t) P T := fun m => clampSI (Hs m) N₀ hN₀ with hH'
  -- the sequences of errors
  set a : ℕ → ℝ≥0∞ := fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖(Hs m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with ha
  set e : ℕ → ℝ≥0∞ := fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖(H' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with he
  have hea : ∀ m, e m ≤ a m := by
    intro m
    refine lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    simp only [hH', eval_clamp]
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (clamp_sub_le (hGr r hr ω))) 2
  have ha0 : Tendsto a atTop (𝓝 0) := hev
  set c : ℝ≥0 → ℕ → ℝ≥0∞ := fun u m => ∫⁻ ω, ‖(H' m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P with hc
  have hc0 : ∀ u ≤ T, Tendsto (c u) atTop (𝓝 0) := by
    intro u hu
    have hb := hint u hu
    have hbound : ∀ m, c u m ≤ 8 * a m + 2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P := by
      intro m
      obtain ⟨D, hDe, hDi, -⟩ := Peng1990.SMP.simple_add (H' m) (Hs m) (-1)
      have h1 : ∀ ω, ‖(H' m).integral S.B u ω - I u ω‖ₑ ^ 2 ≤
          2 * ‖D.integral S.B u ω‖ₑ ^ 2 + 2 * ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 := by
        intro ω
        have := enorm_add_sq_le (D.integral S.B u ω) ((Hs m).integral S.B u ω - I u ω)
        rw [hDi] at this ⊢
        convert this using 3; ring
      have hDm : Measurable fun ω => ‖D.integral S.B u ω‖ₑ ^ 2 :=
        (integral_meas D S.meas u).enorm.pow_const 2
      have h2 : ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P ≤ 4 * a m := by
        calc ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P
            ≤ ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖D.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := iso_le S t T D hu
          _ ≤ ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T, ‖D.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P :=
              lintegral_mono fun ω => lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast hu))
          _ ≤ ∫⁻ ω, (2 * ∫⁻ r in Icc (0:ℝ) T,
                ‖(H' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume +
              2 * ∫⁻ r in Icc (0:ℝ) T,
                ‖(Hs m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume) ∂P := by
              refine lintegral_mono fun ω => ?_
              have hmeas : ∀ H : SimpleIntegrand (S.filt t) S.P T, Measurable (fun r : ℝ =>
                  ‖H.eval r.toNNReal ω - G (min r.toNNReal T) ω‖ₑ ^ 2) := fun H =>
                (((eval_joint H).comp (measurable_id.prodMk measurable_const)).sub
                  ((prog_joint hGp T).measurable.comp (measurable_id.prodMk measurable_const))).enorm.pow_const 2
              have e1 : ∀ H : SimpleIntegrand (S.filt t) S.P T,
                  ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 =
                  ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - G (min r.toNNReal T) ω‖ₑ ^ 2 :=
                fun H => setLIntegral_congr_fun measurableSet_Icc fun r hr => by
                  simp only [min_toNNReal hr.2]
              rw [e1, e1, ← lintegral_const_mul _ (hmeas _), ← lintegral_const_mul _ (hmeas _),
                ← lintegral_add_left ((hmeas _).const_mul _)]
              refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
              simp only [min_toNNReal hr.2]
              have := enorm_add_sq_le ((H' m).eval r.toNNReal ω - G r.toNNReal ω)
                (-((Hs m).eval r.toNNReal ω - G r.toNNReal ω))
              rw [enorm_neg] at this
              rw [hDe]
              convert this using 3; ring
          _ = 2 * e m + 2 * a m := by
              rw [lintegral_add_left ((meas_err (H' m) hGp).const_mul _),
                lintegral_const_mul _ (meas_err (H' m) hGp),
                lintegral_const_mul _ (meas_err (Hs m) hGp)]
          _ ≤ 2 * a m + 2 * a m := by gcongr; exact hea m
          _ = 4 * a m := by ring
      calc c u m ≤ ∫⁻ ω, (2 * ‖D.integral S.B u ω‖ₑ ^ 2 +
            2 * ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2) ∂P := lintegral_mono h1
        _ = 2 * ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P +
            2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P := by
            rw [lintegral_add_left (hDm.const_mul _), lintegral_const_mul' _ _ (by simp),
              lintegral_const_mul' _ _ (by simp)]
        _ ≤ 2 * (4 * a m) + 2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P := by
            gcongr
        _ = 8 * a m + 2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P := by ring
    have hup : Tendsto (fun m => 8 * a m + 2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - I u ω‖ₑ ^ 2 ∂P)
        atTop (𝓝 0) := by
      have := (ENNReal.Tendsto.const_mul ha0 (Or.inr (by simp : (8:ℝ≥0∞) ≠ ⊤))).add
        (ENNReal.Tendsto.const_mul hb (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤)))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le) hbound
  -- `I t = 0` almost surely
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha0 (fun _ => bot_le) hea
  have hIt : ∀ᵐ ω ∂P, I t ω = 0 := by
    have hz : ∀ m, ∫⁻ ω, ‖(H' m).integral S.B t ω‖ₑ ^ 2 ∂P ≤ e m := by
      intro m
      refine (iso_le S t T (H' m) ht).trans (lintegral_mono fun ω => ?_)
      rw [← setLIntegral_congr (Ico_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := (t:ℝ)))]
      calc ∫⁻ r in Ico (0:ℝ) t, ‖(H' m).eval r.toNNReal ω‖ₑ ^ 2
          = ∫⁻ r in Ico (0:ℝ) t, ‖(H' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 := by
            refine setLIntegral_congr_fun measurableSet_Ico fun r hr => ?_
            have hlt : ¬ t ≤ r.toNNReal := not_le.2 ((Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2)
            simp [hGdef, startAt, hlt]
        _ ≤ ∫⁻ r in Icc (0:ℝ) T, ‖(H' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 :=
            lintegral_mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by exact_mod_cast ht)))
    have hbd : ∀ m, ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P ≤ 2 * c t m + 2 * e m := by
      intro m
      have hm1 : Measurable fun ω => ‖(H' m).integral S.B t ω - I t ω‖ₑ ^ 2 :=
        ((integral_meas (H' m) S.meas t).sub (hIm t)).enorm.pow_const 2
      calc ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, (2 * ‖(H' m).integral S.B t ω - I t ω‖ₑ ^ 2 +
            2 * ‖(H' m).integral S.B t ω‖ₑ ^ 2) ∂P := lintegral_mono fun ω => by
            have := enorm_add_sq_le (-((H' m).integral S.B t ω - I t ω)) ((H' m).integral S.B t ω)
            rw [enorm_neg] at this
            convert this using 3; ring
        _ = 2 * c t m + 2 * ∫⁻ ω, ‖(H' m).integral S.B t ω‖ₑ ^ 2 ∂P := by
            rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul' _ _ (by simp),
              lintegral_const_mul' _ _ (by simp)]
        _ ≤ 2 * c t m + 2 * e m := by gcongr; exact hz m
    have hlim : Tendsto (fun m => 2 * c t m + 2 * e m) atTop (𝓝 0) := by
      have := (ENNReal.Tendsto.const_mul (hc0 t ht) (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤))).add
        (ENNReal.Tendsto.const_mul he0 (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤)))
      simpa using this
    have h0 : ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P = 0 := le_antisymm (ge_of_tendsto' hlim hbd) bot_le
    rw [lintegral_eq_zero_iff ((hIm t).enorm.pow_const 2)] at h0
    filter_upwards [h0] with ω hω
    simpa using hω
  -- extraction of a subsequence along which everything converges a.e.
  obtain ⟨φ, hφ, hsum⟩ := extract_summable (s := fun m => a m + c T m + c t m)
    (by simpa using ((ha0.add (hc0 T le_rfl)).add (hc0 t ht)))
  -- the quadratic variation of the truncated simple integrands
  set Q : ℕ → Ω → ℝ := fun k ω => ∑ i : Fin (H' (φ k)).r, ((H' (φ k)).ξ i ω) ^ 2 *
    (((H' (φ k)).t i.succ - (H' (φ k)).t i.castSucc : ℝ≥0) : ℝ) with hQ
  have hQm : ∀ k, Measurable (Q k) := fun k => Finset.measurable_sum _ fun i _ =>
    ((((H' (φ k)).meas i).measurable.mono ((S.filt t).le _) le_rfl).pow_const 2).mul_const _
  have hQint : ∀ k ω, Q k ω = ∫ r in Icc (0:ℝ) T, ((H' (φ k)).eval r.toNNReal ω) ^ 2 :=
    fun k ω => (integral_eval_sq (H' (φ k)) ω).symm
  have hQle : ∀ k ω, Q k ω ≤ N₀ ^ 2 * T := by
    intro k ω
    rw [hQint]
    calc ∫ r in Icc (0:ℝ) T, ((H' (φ k)).eval r.toNNReal ω) ^ 2
        ≤ ∫ r in Icc (0:ℝ) T, N₀ ^ 2 :=
          setIntegral_mono_on (eval_sq_integrableOn _ ω T) (integrableOn_const (by simp))
            measurableSet_Icc fun r _ => by
              simp only [hH', eval_clamp]; exact clamp_sq_le hN₀
      _ = N₀ ^ 2 * T := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
  set E : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal (Real.exp ((H' (φ k)).integral S.B T ω - (1 / 2) * Q k ω)) with hE
  have hEm : ∀ k, Measurable (E k) := fun k =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((integral_meas (H' (φ k)) S.meas T).sub ((hQm k).const_mul _)))
  have h1 : ∀ k, ∫⁻ ω, E k ω ∂P = 1 := fun k =>
    simple_exp_martingale S (filt_le_past S t) (H' (φ k))
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (N₀ ^ 2 * T)) with hC
  have h2 : ∀ k, ∫⁻ ω, E k ω ^ 2 ∂P ≤ C := by
    intro k
    have hm := simple_exp_martingale S (filt_le_past S t) (scaleSI (H' (φ k)) 2)
    have key : ∀ ω, (scaleSI (H' (φ k)) 2).integral S.B T ω - (1 / 2) *
        ∑ i : Fin (scaleSI (H' (φ k)) 2).r, ((scaleSI (H' (φ k)) 2).ξ i ω) ^ 2 *
          (((scaleSI (H' (φ k)) 2).t i.succ - (scaleSI (H' (φ k)) 2).t i.castSucc : ℝ≥0) : ℝ) =
        2 * (H' (φ k)).integral S.B T ω - 2 * Q k ω := by
      intro ω
      rw [integral_scale]
      show 2 * _ - (1 / 2) * ∑ i : Fin (H' (φ k)).r, (2 * (H' (φ k)).ξ i ω) ^ 2 *
          (((H' (φ k)).t i.succ - (H' (φ k)).t i.castSucc : ℝ≥0) : ℝ) = _
      simp only [hQ]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    calc ∫⁻ ω, E k ω ^ 2 ∂P
        ≤ ∫⁻ ω, C * ENNReal.ofReal (Real.exp (2 * (H' (φ k)).integral S.B T ω - 2 * Q k ω)) ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [hE, hC]
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add, ← Real.exp_nat_mul]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have := hQle k ω
          push_cast
          linarith
      _ = C * 1 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hm]
          congr 1
          exact lintegral_congr fun ω => by rw [key ω]
      _ = C := mul_one C
  -- pathwise convergence along the subsequence
  have hsl : ∀ m, a m ≤ a m + c T m + c t m := fun m => le_add_right (le_add_right le_rfl)
  have hsT : ∀ m, c T m ≤ a m + c T m + c t m := fun m => le_add_right (le_add_left le_rfl)
  have hfin : ∀ {f : ℕ → ℝ≥0∞}, (∀ k, f k ≤ a (φ k) + c T (φ k) + c t (φ k)) → ∑' k, f k ≠ ⊤ :=
    fun hf => ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hf)
  have AT : ∀ᵐ ω ∂P, Tendsto (fun k => ‖(H' (φ k)).integral S.B T ω - I T ω‖ₑ ^ 2) atTop (𝓝 0) :=
    ae_tendsto_of_summable (fun k => (((integral_meas (H' (φ k)) S.meas T).sub
      (hIm T)).enorm.pow_const 2).aemeasurable) (hfin fun k => hsT (φ k))
  have AE : ∀ᵐ ω ∂P, Tendsto (fun k => ∫⁻ r in Icc (0:ℝ) T,
      ‖(H' (φ k)).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2) atTop (𝓝 0) :=
    ae_tendsto_of_summable (fun k => (meas_err (H' (φ k)) hGp).aemeasurable)
      (hfin fun k => (hea (φ k)).trans (hsl (φ k)))
  have hGint : ∀ ω, ∫ r in Icc (0:ℝ) T, (G r.toNNReal ω) ^ 2 =
      ∫ r in Icc (t:ℝ) T, (β r.toNNReal ω) ^ 2 := by
    intro ω
    have hpt : ∀ r ∈ Icc (0:ℝ) T, (G r.toNNReal ω) ^ 2 =
        (Icc (t:ℝ) T).indicator (fun r => (β r.toNNReal ω) ^ 2) r := by
      intro r hr
      by_cases h : (t:ℝ) ≤ r
      · have h' : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr.1).2 h
        rw [indicator_of_mem (show r ∈ Icc (t:ℝ) T from ⟨h, hr.2⟩)]
        simp [hGdef, startAt, h']
      · have h' : ¬ t ≤ r.toNNReal := not_le.2 ((Real.toNNReal_lt_iff_lt_coe hr.1).2 (not_le.1 h))
        rw [indicator_of_notMem (fun hm => h hm.1)]
        simp [hGdef, startAt, h']
    rw [setIntegral_congr_fun measurableSet_Icc hpt, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.2 (Icc_subset_Icc (by positivity) le_rfl)]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k => E k ω) atTop (𝓝 (ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)))) := by
    filter_upwards [AT, AE, hIt] with ω hωT hωE hωt
    have hX := tendsto_of_enorm_sq hωT
    have hgm : AEStronglyMeasurable (fun r : ℝ => G r.toNNReal ω) (volume.restrict (Icc (0:ℝ) T)) :=
      (((prog_joint hGp T).measurable.comp (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable).congr
        ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => by
          simp only [Function.comp_apply, id, min_toNNReal hr.2]))
    have hQt := int_sq_tendsto (f := fun k r => (H' (φ k)).eval r.toNNReal ω)
      (g := fun r => G r.toNNReal ω) (N := N₀)
      (fun k => (eval_meas_path _ ω).aestronglyMeasurable) hgm
      (fun k r _ => by simp only [hH', eval_clamp]; exact clamp_abs hN₀) (fun r hr => hGr r hr ω) hωE
    rw [hGint] at hQt
    have hexp : Tendsto (fun k => (H' (φ k)).integral S.B T ω - (1 / 2) * Q k ω) atTop
        (𝓝 (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) := by
      rw [hωt, sub_zero]
      simp only [hQint]
      exact hX.sub (hQt.const_mul _)
    exact ((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp hexp
  exact lint_eq_one_of_L2 hEm h1 ENNReal.ofReal_ne_top h2 hlim

end K1b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace ItoEx

open K1b

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Itô isometry (inequality, lintegral form) for simple integrands of the Brownian filtration. -/
lemma isoG (S : Setting Ω) {T : ℝ≥0}
    (K : SimpleIntegrand (brownianFiltration (ZeroJ.stdBrownian S)) S.P T) {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖K.integral S.B u ω‖ₑ ^ 2 ∂S.P ≤
      ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖K.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
  have := S.isProb
  have hB := ZeroJ.stdBrownian S
  have h1 := Peng1990.SMP.simple_isometry hB K K 0 0 hu
  have hm : MemLp (K.integral S.B u) 2 S.P := Peng1990.SMP.simple_integral_memLp hB K 0 u
  simp only [if_true] at h1
  have hL : ∫⁻ ω, ‖K.integral S.B u ω‖ₑ ^ 2 ∂S.P =
      ENNReal.ofReal (∫ ω, K.integral S.B u ω * K.integral S.B u ω ∂S.P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa [sq] using hm.integrable_sq)
      (Filter.Eventually.of_forall fun ω => mul_self_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  rw [hL]
  have h1' : ∫ ω, K.integral S.B u ω * K.integral S.B u ω ∂S.P =
      ∫ ω, ∫ s in Icc (0:ℝ) u, K.eval s.toNNReal ω * K.eval s.toNNReal ω ∂volume ∂S.P := h1
  rw [h1']
  simp_rw [lint_eval_sq K _ u, sq]
  by_cases hint : Integrable (fun ω => ∫ r in Icc (0:ℝ) u, K.eval r.toNNReal ω * K.eval r.toNNReal ω)
    S.P
  · rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω =>
      setIntegral_nonneg measurableSet_Icc fun r _ => mul_self_nonneg _)]
  · rw [integral_undef hint]; simp

/-- Two approximating sequences of simple integrands have the same `L²` limit of integrals. -/
lemma transfer (S : Setting Ω) {T : ℝ≥0}
    (Hs Hs' : ℕ → SimpleIntegrand (brownianFiltration (ZeroJ.stdBrownian S)) S.P T)
    {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive (brownianFiltration (ZeroJ.stdBrownian S)) G)
    (ha : Tendsto (fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
      ‖(Hs m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P) atTop (𝓝 0))
    (ha' : Tendsto (fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
      ‖(Hs' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P) atTop (𝓝 0))
    {J : Ω → ℝ} {u : ℝ≥0} (hu : u ≤ T)
    (hb : Tendsto (fun m => ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂S.P) atTop (𝓝 0)) :
    Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral S.B u ω - J ω‖ₑ ^ 2 ∂S.P) atTop (𝓝 0) := by
  have := S.isProb
  set P := S.P
  set a : ℕ → ℝ≥0∞ := fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖(Hs m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with haDef
  set a' : ℕ → ℝ≥0∞ := fun m => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖(Hs' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with ha'Def
  have hbound : ∀ m, ∫⁻ ω, ‖(Hs m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P ≤
      4 * a m + 4 * a' m + 2 * ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P := by
    intro m
    obtain ⟨D, hDe, hDi, -⟩ := Peng1990.SMP.simple_add (Hs m) (Hs' m) (-1)
    have h1 : ∀ ω, ‖(Hs m).integral S.B u ω - J ω‖ₑ ^ 2 ≤
        2 * ‖D.integral S.B u ω‖ₑ ^ 2 + 2 * ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 := by
      intro ω
      have := enorm_add_sq_le (D.integral S.B u ω) ((Hs' m).integral S.B u ω - J ω)
      rw [hDi] at this ⊢
      convert this using 3; ring
    have hDm : Measurable fun ω => ‖D.integral S.B u ω‖ₑ ^ 2 :=
      (integral_meas D S.meas u).enorm.pow_const 2
    have h2 : ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P ≤ 2 * a m + 2 * a' m := by
      calc ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P
          ≤ ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖D.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := isoG S D hu
        _ ≤ ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T, ‖D.eval r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P :=
            lintegral_mono fun ω => lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast hu))
        _ ≤ ∫⁻ ω, (2 * ∫⁻ r in Icc (0:ℝ) T,
              ‖(Hs m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume +
            2 * ∫⁻ r in Icc (0:ℝ) T,
              ‖(Hs' m).eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 ∂volume) ∂P := by
            refine lintegral_mono fun ω => ?_
            have hmeas : ∀ H : SimpleIntegrand (brownianFiltration (ZeroJ.stdBrownian S)) S.P T,
                Measurable (fun r : ℝ => ‖H.eval r.toNNReal ω - G (min r.toNNReal T) ω‖ₑ ^ 2) :=
              fun H => by
                have hj : Measurable (fun p : ℝ × Ω =>
                    ‖H.eval p.1.toNNReal p.2 - G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
                  ((eval_joint H).sub (prog_joint hG T).measurable).enorm.pow_const 2
                exact Measurable.of_uncurry_right (f := fun (r : ℝ) (w : Ω) =>
                  ‖H.eval r.toNNReal w - G (min r.toNNReal T) w‖ₑ ^ 2) hj
            have e1 : ∀ H : SimpleIntegrand (brownianFiltration (ZeroJ.stdBrownian S)) S.P T,
                ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - G r.toNNReal ω‖ₑ ^ 2 =
                ∫⁻ r in Icc (0:ℝ) T, ‖H.eval r.toNNReal ω - G (min r.toNNReal T) ω‖ₑ ^ 2 :=
              fun H => setLIntegral_congr_fun measurableSet_Icc fun r hr => by
                simp only [min_toNNReal hr.2]
            rw [e1, e1, ← lintegral_const_mul _ (hmeas _), ← lintegral_const_mul _ (hmeas _),
              ← lintegral_add_left ((hmeas _).const_mul _)]
            refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
            simp only [min_toNNReal hr.2]
            have := enorm_add_sq_le ((Hs m).eval r.toNNReal ω - G r.toNNReal ω)
              (-((Hs' m).eval r.toNNReal ω - G r.toNNReal ω))
            rw [enorm_neg] at this
            rw [hDe]
            convert this using 3; ring
        _ = 2 * a m + 2 * a' m := by
            rw [lintegral_add_left ((meas_err (Hs m) hG).const_mul _),
              lintegral_const_mul _ (meas_err (Hs m) hG),
              lintegral_const_mul _ (meas_err (Hs' m) hG)]
    calc ∫⁻ ω, ‖(Hs m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, (2 * ‖D.integral S.B u ω‖ₑ ^ 2 +
          2 * ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2) ∂P := lintegral_mono h1
      _ = 2 * ∫⁻ ω, ‖D.integral S.B u ω‖ₑ ^ 2 ∂P +
          2 * ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P := by
          rw [lintegral_add_left (hDm.const_mul _), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * (2 * a m + 2 * a' m) + 2 * ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P := by
          gcongr
      _ = 4 * a m + 4 * a' m + 2 * ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P := by ring
  have hup : Tendsto (fun m => 4 * a m + 4 * a' m +
      2 * ∫⁻ ω, ‖(Hs' m).integral S.B u ω - J ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have := ((ENNReal.Tendsto.const_mul ha (Or.inr (by simp : (4:ℝ≥0∞) ≠ ⊤))).add
      (ENNReal.Tendsto.const_mul ha' (Or.inr (by simp : (4:ℝ≥0∞) ≠ ⊤)))).add
      (ENNReal.Tendsto.const_mul hb (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤)))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le) hbound

/-- Integrating against the shifted Brownian motion removes the part of the simple integral
before time `t`. -/
lemma integral_shiftB (S : Setting Ω) (t : ℝ≥0) {𝓕 : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    (H : SimpleIntegrand 𝓕 S.P T) (u : ℝ≥0) (ω : Ω) :
    H.integral (S.shiftB t) u ω = H.integral S.B u ω - H.integral S.B (min u t) ω := by
  simp only [SimpleIntegrand.integral, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ a : ℝ≥0, S.shiftB t a ω = S.B a ω - S.B (min a t) ω := by
    intro a
    simp only [Setting.shiftB]
    rcases le_total a t with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  rw [key, key, min_assoc, min_assoc]
  ring

/-- The simple integral against the shifted Brownian motion is adapted to the shifted
filtration. -/
lemma integral_shiftB_meas (S : Setting Ω) (t : ℝ≥0) {T : ℝ≥0}
    (H : SimpleIntegrand (S.filt t) S.P T) (u : ℝ≥0) :
    StronglyMeasurable[S.filt t u] (H.integral (S.shiftB t) u) := by
  have hsh : ∀ j : ℝ≥0, j ≤ u → StronglyMeasurable[S.filt t u] (S.shiftB t j) := fun j hj =>
    (Filtration.stronglyAdapted_natural (u := S.shiftB t)
      (fun _ => ((S.meas _).sub (S.meas _)).stronglyMeasurable) j).mono ((S.filt t).mono hj)
  show StronglyMeasurable[S.filt t u] (fun ω => ∑ i : Fin H.r, H.ξ i ω *
    (S.shiftB t (min (H.t i.succ) u) ω - S.shiftB t (min (H.t i.castSucc) u) ω))
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  by_cases hi : H.t i.castSucc ≤ u
  · exact ((H.meas i).mono ((S.filt t).mono hi)).mul
      ((hsh _ (min_le_right _ _)).sub (hsh _ (min_le_right _ _)))
  · have h1 : u ≤ H.t i.castSucc := le_of_lt (not_le.1 hi)
    have h2 : u ≤ H.t i.succ := le_trans h1 (H.mono (Fin.castSucc_le_succ i))
    have : (fun ω => H.ξ i ω * (S.shiftB t (min (H.t i.succ) u) ω -
        S.shiftB t (min (H.t i.castSucc) u) ω)) = fun _ => 0 := by
      funext ω; rw [min_eq_right h1, min_eq_right h2]; ring
    rw [this]; exact stronglyMeasurable_const

/-- Existence of the Itô integral in the shifted filtration `𝔽ᵗ` for an `L²` progressive
integrand vanishing before `t`. -/
theorem ito_exists_filt (S : Setting Ω) (t T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ)
    (hH : L2F (S.filt t) S.P T H) (h0 : ∀ s : ℝ≥0, s < t → ∀ ω, H s ω = 0) :
    ∃ J, IsItoIntegral (S.filt t) S.P T S.B H J := by
  have := S.isProb
  set P := S.P
  have hB := ZeroJ.stdBrownian S
  have hle : S.filt t ≤ brownianFiltration hB := fun s => ZeroJ.filt_le S t s
  have hHG : L2F (brownianFiltration hB) P T H := ⟨ZeroJ.isStronglyProgressive_mono hle hH.1, hH.2⟩
  obtain ⟨J', hJ', -⟩ := Peng1990.SMP.ito_exists hB 0 hHG
  obtain ⟨-, hJ'a, Hs', ha', hb'⟩ := hJ'
  have hJ'm : ∀ u, Measurable (J' u) := fun u => ((hJ'a u).mono ((brownianFiltration hB).le u)).measurable
  obtain ⟨Hs, hHs⟩ := Peng1990.SMP.simple_dense H hH
  have ha : Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) T,
      ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P) atTop (𝓝 0) :=
    (hHs 2 one_le_two hH).2
  set HsG := fun m => ZeroJ.liftSI hle (Hs m) with hHsG
  have hc : ∀ u ≤ T, Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral S.B u ω - J' u ω‖ₑ ^ 2 ∂P)
      atTop (𝓝 0) := fun u hu => transfer S HsG Hs' hHG.1 ha ha' hu (hb' u hu)
  -- the part of the simple integrals before `t` vanishes in `L²`
  have hpre : ∀ u ≤ T, Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral S.B (min u t) ω‖ₑ ^ 2 ∂P)
      atTop (𝓝 0) := by
    intro u hu
    have hut : min u t ≤ T := le_trans (min_le_left _ _) hu
    have hz : ∀ m, ∫⁻ ω, ‖(Hs m).integral S.B (min u t) ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) T,
        ‖(Hs m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
      intro m
      refine (isoG S (HsG m) hut).trans (lintegral_mono fun ω => ?_)
      rw [← setLIntegral_congr (Ico_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := ((min u t : ℝ≥0) : ℝ)))]
      calc ∫⁻ r in Ico (0:ℝ) (min u t : ℝ≥0), ‖(HsG m).eval r.toNNReal ω‖ₑ ^ 2
          = ∫⁻ r in Ico (0:ℝ) (min u t : ℝ≥0), ‖(Hs m).eval r.toNNReal ω - H r.toNNReal ω‖ₑ ^ 2 := by
            refine setLIntegral_congr_fun measurableSet_Ico fun r hr => ?_
            have hlt : r.toNNReal < t := lt_of_lt_of_le ((Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2)
              (min_le_right _ _)
            rw [h0 _ hlt ω, sub_zero]; rfl
        _ ≤ ∫⁻ r in Icc (0:ℝ) T, ‖(Hs m).eval r.toNNReal ω - H r.toNNReal ω‖ₑ ^ 2 :=
            lintegral_mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by exact_mod_cast hut)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha (fun _ => bot_le) hz
  -- the shifted simple integrals converge to `J'`
  have hsh : ∀ u ≤ T, Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral (S.shiftB t) u ω - J' u ω‖ₑ ^ 2 ∂P)
      atTop (𝓝 0) := by
    intro u hu
    have hbd : ∀ m, ∫⁻ ω, ‖(Hs m).integral (S.shiftB t) u ω - J' u ω‖ₑ ^ 2 ∂P ≤
        2 * ∫⁻ ω, ‖(Hs m).integral S.B u ω - J' u ω‖ₑ ^ 2 ∂P +
        2 * ∫⁻ ω, ‖(Hs m).integral S.B (min u t) ω‖ₑ ^ 2 ∂P := by
      intro m
      have hm1 : Measurable fun ω => ‖(Hs m).integral S.B u ω - J' u ω‖ₑ ^ 2 :=
        ((integral_meas (Hs m) S.meas u).sub (hJ'm u)).enorm.pow_const 2
      rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
        ← lintegral_add_left (hm1.const_mul _)]
      refine lintegral_mono fun ω => ?_
      have := enorm_add_sq_le ((Hs m).integral S.B u ω - J' u ω) (-(Hs m).integral S.B (min u t) ω)
      rw [enorm_neg] at this
      rw [integral_shiftB]
      convert this using 3; ring
    have hup := (ENNReal.Tendsto.const_mul (hc u hu) (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤))).add
      (ENNReal.Tendsto.const_mul (hpre u hu) (Or.inr (by simp : (2:ℝ≥0∞) ≠ ⊤)))
    simp only [mul_zero, add_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le) hbd
  -- a.e. convergent subsequences, time by time
  have hφ : ∀ u : ℝ≥0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∑' k, ∫⁻ ω,
      ‖(Hs (φ k)).integral (S.shiftB t) (min u T) ω - J' (min u T) ω‖ₑ ^ 2 ∂P ≠ ⊤ :=
    fun u => extract_summable (hsh _ (min_le_right _ _))
  choose φ _hφm hφs using hφ
  have hshm : ∀ m u, Measurable ((Hs m).integral (S.shiftB t) u) := fun m u =>
    integral_meas (Hs m) (fun s => (S.meas _).sub (S.meas _)) u
  set J : ℝ≥0 → Ω → ℝ := fun u ω =>
    limUnder atTop (fun k => (Hs (φ u k)).integral (S.shiftB t) (min u T) ω) with hJdef
  have hJm : ∀ u, StronglyMeasurable[S.filt t u] (J u) := by
    intro u
    have h := @StronglyMeasurable.limUnder ℕ Ω ℝ (S.filt t (min u T)) _ _ atTop _
      (fun k => (Hs (φ u k)).integral (S.shiftB t) (min u T)) _ _
      (fun k => integral_shiftB_meas S t (Hs (φ u k)) (min u T))
    exact h.mono ((S.filt t).mono (min_le_left _ _))
  have hJae : ∀ u ≤ T, J u =ᵐ[P] J' u := by
    intro u hu
    have hae := ae_tendsto_of_summable (μ := P) (fun k => (((hshm (φ u k) (min u T)).sub
      (hJ'm (min u T))).enorm.pow_const 2).aemeasurable) (hφs u)
    filter_upwards [hae] with ω hω
    have h1 := tendsto_of_enorm_sq hω
    simp only [hJdef]
    rw [h1.limUnder_eq, min_eq_left hu]
  refine ⟨J, hH, hJm, Hs, ha, fun u hu => ?_⟩
  refine (hc u hu).congr' (Eventually.of_forall fun m => ?_)
  refine lintegral_congr_ae ?_
  filter_upwards [hJae u hu] with ω hω
  rw [hω]

end ItoEx
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace QVB

open K1b

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma ofReal_int_le {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi]; simp

/-- Itô isometry for the difference of two Itô integrals in the shifted filtration
(inequality, lintegral form). -/
lemma ito_iso_diff (S : Setting Ω) {t T : ℝ≥0} {H₁ H₂ J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoIntegral (S.filt t) S.P T S.B H₁ J₁) (h₂ : IsItoIntegral (S.filt t) S.P T S.B H₂ J₂)
    {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P ≤
      ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T, ‖H₁ r.toNNReal ω - H₂ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
  have := S.isProb
  have hB := ZeroJ.stdBrownian S
  have hle : S.filt t ≤ brownianFiltration hB := fun s => ZeroJ.filt_le S t s
  have h₁' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H₁ J₁ := ZeroJ.isItoIntegral_mono hle h₁
  have h₂' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) H₂ J₂ := ZeroJ.isItoIntegral_mono hle h₂
  have hd := Peng1990.SMP.ito_add (fun s => S.meas s) h₁' (Peng1990.SMP.ito_smul h₂' (-1))
  have iso := Peng1990.SMP.ito_isometry (j := 0) (j' := 0) hB hd hd hu
  have hm := Peng1990.SMP.ito_memLp (j := 0) hB hd hu
  simp only [if_true] at iso
  have hL : ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P =
      ENNReal.ofReal (∫ ω, (J₁ u ω + -1 * J₂ u ω) * (J₁ u ω + -1 * J₂ u ω) ∂S.P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa [sq] using hm.integrable_sq)
      (Filter.Eventually.of_forall fun ω => mul_self_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
    ring_nf
  rw [hL, iso]
  refine (ofReal_int_le (Filter.Eventually.of_forall fun ω =>
    setIntegral_nonneg measurableSet_Icc fun r _ => mul_self_nonneg _)).trans
    (lintegral_mono fun ω => ?_)
  refine (ofReal_int_le (Filter.Eventually.of_forall fun r => mul_self_nonneg _)).trans ?_
  refine le_trans (le_of_eq (lintegral_congr fun r => ?_))
    (lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast hu)))
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  ring_nf

lemma clamp_eq_self {N x : ℝ} (h : |x| ≤ N) : clamp N x = x := by
  have := abs_le.1 h
  unfold clamp; rw [min_eq_right this.2, max_eq_right this.1]

lemma clamp_abs_le {N x : ℝ} (hN : 0 ≤ N) : |clamp N x| ≤ |x| := by
  have := clamp_sub_le (N := N) (x := x) (y := 0) (by simpa using hN)
  simpa using this

lemma clamp_sub_self_le {N x : ℝ} (hN : 0 ≤ N) : |clamp N x - x| ≤ |x| := by
  unfold clamp
  rcases le_total x N with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-N) x with h2 | h2
    · rw [max_eq_right h2]; simp
    · rw [max_eq_left h2, abs_le, abs_of_nonpos (by linarith)]; constructor <;> linarith
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_le, abs_of_nonneg (by linarith)]
    constructor <;> linarith

lemma startAt_clamp (t : ℝ≥0) (β : ℝ≥0 → Ω → ℝ) {N : ℝ} (hN : 0 ≤ N) :
    startAt t (fun r ω => clamp N (β r ω)) = fun s ω => clamp N (startAt t β s ω) := by
  funext s ω; simp only [startAt]; split_ifs <;> simp [clamp_zero hN]

lemma startAt_smul (t : ℝ≥0) (β : ℝ≥0 → Ω → ℝ) (c : ℝ) :
    startAt t (fun r ω => c * β r ω) = fun s ω => c * startAt t β s ω := by
  funext s ω; simp only [startAt]; split_ifs <;> simp

lemma L2F_clamp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) {N : ℝ} (hN : 0 ≤ N) : L2F 𝓕 P T (fun s ω => clamp N (G s ω)) := by
  refine ⟨fun i => (clamp_continuous N).comp_stronglyMeasurable (hG.1 i), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_) hG.2
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (clamp_abs_le hN)) 2

/-- Measurability of a path of a progressive process. -/
lemma path_meas {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (T : ℝ≥0) (ω : Ω) : Measurable (fun r : ℝ => G (min r.toNNReal T) ω) :=
  Measurable.of_uncurry_right (f := fun (r : ℝ) (w : Ω) => G (min r.toNNReal T) w)
    (prog_joint hG T).measurable

/-- On `[t, T]`, the path of `β` agrees with the path of the progressive process `startAt t β`. -/
lemma path_aesm {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => β r.toNNReal ω) (volume.restrict (Icc (t:ℝ) T)) := by
  refine (path_meas hG T ω).aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun r hr => ?_))
  have h1 : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans (by positivity) hr.1)).2 hr.1
  simp only [min_toNNReal hr.2, startAt, h1, if_true]

/-- Bounded quadratic variation gives a square-integrable path with energy at most `max k 0`. -/
lemma qv_path {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {k : ℝ} (ω : Ω)
    (hβ : ∫⁻ r in Icc (t:ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ≤ ENNReal.ofReal k) :
    IntegrableOn (fun r : ℝ => (β r.toNNReal ω) ^ 2) (Icc (t:ℝ) T) ∧
      ∫ r in Icc (t:ℝ) T, (β r.toNNReal ω) ^ 2 ≤ max k 0 := by
  have hm := path_aesm (T := T) hG ω
  have heq : ∫⁻ r in Icc (t:ℝ) T, ‖(β r.toNNReal ω) ^ 2‖ₑ = ∫⁻ r in Icc (t:ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 :=
    lintegral_congr fun r => by rw [enorm_pow]
  have hint : IntegrableOn (fun r : ℝ => (β r.toNNReal ω) ^ 2) (Icc (t:ℝ) T) :=
    ⟨hm.pow 2, by
      rw [hasFiniteIntegral_iff_enorm, heq]
      exact lt_of_le_of_lt hβ ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have h1 : ENNReal.ofReal (∫ r in Icc (t:ℝ) T, (β r.toNNReal ω) ^ 2) ≤ ENNReal.ofReal (max k 0) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun r => sq_nonneg _)]
    refine le_trans (le_of_eq (lintegral_congr fun r => ?_)) (hβ.trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 h1

/-- Unit mean of the stochastic exponential for integrands of bounded quadratic variation. -/
theorem exp_qv_bdd (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) (k : ℝ)
    (hβ : ∀ ω, ∫⁻ r in Icc (t:ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ≤ ENNReal.ofReal k)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P = 1 := by
  have := S.isProb
  set P := S.P
  set G := startAt t β with hGdef
  have hGL : L2F (S.filt t) P T G := hI.1
  have hIm : ∀ u, Measurable (I u) := fun u => ((hI.2.1 u).mono ((S.filt t).le u)).measurable
  set k' := max k 0 with hk'
  have hk'0 : 0 ≤ k' := le_max_right _ _
  set βN : ℕ → ℝ≥0 → Ω → ℝ := fun N r ω => clamp N (β r ω) with hβN
  have hGN : ∀ N : ℕ, startAt t (βN N) = fun s ω => clamp N (G s ω) := fun N =>
    startAt_clamp t β (Nat.cast_nonneg N)
  have hLN : ∀ N : ℕ, L2F (S.filt t) P T (startAt t (βN N)) := fun N => by
    rw [hGN N]; exact L2F_clamp hGL (Nat.cast_nonneg N)
  have h0N : ∀ N : ℕ, ∀ s : ℝ≥0, s < t → ∀ ω, startAt t (βN N) s ω = 0 := by
    intro N s hs ω; simp [startAt, not_le.2 hs]
  choose IN hIN using fun N => ItoEx.ito_exists_filt S t T _ (hLN N) (h0N N)
  have hINm : ∀ N u, Measurable (IN N u) := fun N u =>
    (((hIN N).2.1 u).mono ((S.filt t).le u)).measurable
  -- path facts
  have hpath : ∀ ω, IntegrableOn (fun r : ℝ => (β r.toNNReal ω) ^ 2) (Icc (t:ℝ) T) ∧
      ∫ r in Icc (t:ℝ) T, (β r.toNNReal ω) ^ 2 ≤ k' := fun ω => qv_path hGL.1 ω (hβ ω)
  have hpN : ∀ N : ℕ, ∀ ω, ∫ r in Icc (t:ℝ) T, (βN N r.toNNReal ω) ^ 2 ≤ k' := by
    intro N ω
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun r => sq_nonneg _)
      (hpath ω).1 (Eventually.of_forall fun r => ?_)) (hpath ω).2
    simp only [hβN]
    rw [← sq_abs, ← sq_abs (β _ _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (clamp_abs_le (Nat.cast_nonneg N)) 2
  -- the exponentials of the truncations
  set E : ℕ → Ω → ℝ≥0∞ := fun N ω => ENNReal.ofReal (Real.exp
    (IN N T ω - IN N t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (βN N r.toNNReal ω) ^ 2)) with hEdef
  have hQNm : ∀ N : ℕ, Measurable (fun ω => ∫ r in Icc (t : ℝ) T, (βN N r.toNNReal ω) ^ 2) := by
    intro N
    have hj : Measurable (fun p : ℝ × Ω =>
        (Icc (t:ℝ) T).indicator (fun r => (clamp N (G (min r.toNNReal T) p.2)) ^ 2) p.1) := by
      refine Measurable.indicator ?_ (measurableSet_Icc.preimage measurable_fst)
      exact ((clamp_continuous N).measurable.comp (prog_joint hGL.1 T).measurable).pow_const 2
    have := (hj.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure ℝ))).measurable
    convert this using 1
    funext ω
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ Icc (t:ℝ) T
    · have h1 : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans (by positivity) hr.1)).2 hr.1
      simp only [indicator_of_mem hr, min_toNNReal hr.2, hGdef, startAt, h1, if_true, hβN]
    · simp only [indicator_of_notMem hr]
  have hEm : ∀ N, Measurable (E N) := fun N => ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (((hINm N T).sub (hINm N t)).sub ((hQNm N).const_mul _)))
  have h1 : ∀ N, ∫⁻ ω, E N ω ∂P = 1 := fun N =>
    exp_bdd S t T ht (βN N) (IN N) N (fun r _ _ ω => clamp_abs (Nat.cast_nonneg N)) (hIN N)
  have h2 : ∀ N, ∫⁻ ω, E N ω ^ 2 ∂P ≤ ENNReal.ofReal (Real.exp k') := by
    intro N
    have hm := exp_bdd S t T ht (fun r ω => 2 * βN N r ω) (fun u ω => 2 * IN N u ω) (2 * N)
      (fun r _ _ ω => by
        rw [abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (clamp_abs (Nat.cast_nonneg N)) (by norm_num))
      (by rw [startAt_smul]; exact Peng1990.SMP.ito_smul (hIN N) 2)
    calc ∫⁻ ω, E N ω ^ 2 ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp k') * ENNReal.ofReal (Real.exp (2 * IN N T ω - 2 * IN N t ω -
            (1 / 2) * ∫ r in Icc (t : ℝ) T, (2 * βN N r.toNNReal ω) ^ 2)) ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [hEdef]
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add, ← Real.exp_nat_mul]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h4 : ∫ r in Icc (t : ℝ) T, (2 * βN N r.toNNReal ω) ^ 2 =
              4 * ∫ r in Icc (t : ℝ) T, (βN N r.toNNReal ω) ^ 2 := by
            rw [← integral_const_mul]; congr 1; funext r; ring
          rw [h4]
          have := hpN N ω
          push_cast
          linarith
      _ = ENNReal.ofReal (Real.exp k') * 1 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hm]
      _ = ENNReal.ofReal (Real.exp k') := mul_one _
  -- `L²` convergence of the truncated integrals
  set e : ℕ → ℝ≥0∞ := fun N => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖clamp N (G r.toNNReal ω) - G r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with he
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hGL.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  have he0 : Tendsto e atTop (𝓝 0) := by
    have hpt : ∀ N : ℕ, ∀ ω r, ‖clamp N (G r ω) - G r ω‖ₑ ^ 2 ≤ ‖G r ω‖ₑ ^ 2 := by
      intro N ω r
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (clamp_sub_self_le (Nat.cast_nonneg N))) 2
    have hmeasN : ∀ N : ℕ, Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T,
        ‖clamp N (G r.toNNReal ω) - G r.toNNReal ω‖ₑ ^ 2) := by
      intro N
      have hj : Measurable (fun p : ℝ × Ω =>
          ‖clamp N (G (min p.1.toNNReal T) p.2) - G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
        (((clamp_continuous N).measurable.comp (prog_joint hGL.1 T).measurable).sub
          (prog_joint hGL.1 T).measurable).enorm.pow_const 2
      have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
      convert this using 1
      funext ω
      refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      simp only [min_toNNReal hr.2]
    have h0 : (0 : ℝ≥0∞) = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence _ hmeasN
      (fun N => Eventually.of_forall fun ω => lintegral_mono fun r => hpt N ω _) hGL.2.ne ?_
    filter_upwards [ae_lt_top' hGm.aemeasurable hGL.2.ne] with ω hω
    have h0' : (0 : ℝ≥0∞) = ∫⁻ r in Icc (0:ℝ) T, (0 : ℝ≥0∞) := by simp
    rw [h0']
    refine tendsto_lintegral_of_dominated_convergence' (fun r => ‖G r.toNNReal ω‖ₑ ^ 2) ?_
      (fun N => Eventually.of_forall fun r => hpt N ω _) hω.ne (Eventually.of_forall fun r => ?_)
    · intro N
      have hj : Measurable (fun p : ℝ × Ω =>
          ‖clamp N (G (min p.1.toNNReal T) p.2) - G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
        (((clamp_continuous N).measurable.comp (prog_joint hGL.1 T).measurable).sub
          (prog_joint hGL.1 T).measurable).enorm.pow_const 2
      have hm := Measurable.of_uncurry_right (f := fun (r : ℝ) (w : Ω) =>
        ‖clamp N (G (min r.toNNReal T) w) - G (min r.toNNReal T) w‖ₑ ^ 2) hj (y := ω)
      refine hm.aemeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => ?_))
      simp only [min_toNNReal hr.2]
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈|G r.toNNReal ω|⌉₊) fun N hN => ?_
      rw [clamp_eq_self (le_trans (Nat.le_ceil _) (by exact_mod_cast hN))]
      simp
  set c : ℝ≥0 → ℕ → ℝ≥0∞ := fun u N => ∫⁻ ω, ‖IN N u ω - I u ω‖ₑ ^ 2 ∂P with hc
  have hc0 : ∀ u ≤ T, Tendsto (c u) atTop (𝓝 0) := fun u hu =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 (fun _ => bot_le)
      fun N => (ito_iso_diff S (hIN N) hI hu).trans (le_of_eq (by rw [hGN N]))
  obtain ⟨φ, hφ, hsum⟩ := extract_summable (s := fun N => c T N + c t N)
    (by simpa using (hc0 T le_rfl).add (hc0 t ht))
  have AT : ∀ᵐ ω ∂P, Tendsto (fun j => ‖IN (φ j) T ω - I T ω‖ₑ ^ 2) atTop (𝓝 0) :=
    ae_tendsto_of_summable (fun j => (((hINm _ T).sub (hIm T)).enorm.pow_const 2).aemeasurable)
      (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun j => le_self_add))
  have At : ∀ᵐ ω ∂P, Tendsto (fun j => ‖IN (φ j) t ω - I t ω‖ₑ ^ 2) atTop (𝓝 0) :=
    ae_tendsto_of_summable (fun j => (((hINm _ t).sub (hIm t)).enorm.pow_const 2).aemeasurable)
      (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun j => le_add_self))
  have hQ : ∀ ω, Tendsto (fun j => ∫ r in Icc (t : ℝ) T, (βN (φ j) r.toNNReal ω) ^ 2) atTop
      (𝓝 (∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) := by
    intro ω
    refine tendsto_integral_of_dominated_convergence (fun r => (β r.toNNReal ω) ^ 2)
      (fun j => ((clamp_continuous _).comp_aestronglyMeasurable (path_aesm (T := T) hGL.1 ω)).pow 2)
      (hpath ω).1 (fun j => Eventually.of_forall fun r => ?_) (Eventually.of_forall fun r => ?_)
    · rw [Real.norm_eq_abs, abs_pow, ← sq_abs (β _ _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clamp_abs_le (Nat.cast_nonneg _)) 2
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈|β r.toNNReal ω|⌉₊) fun j hj => ?_
      simp only [hβN]
      rw [clamp_eq_self (le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hj (hφ.id_le j)))]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j => E (φ j) ω) atTop (𝓝 (ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)))) := by
    filter_upwards [AT, At] with ω hT ht'
    have h := ((tendsto_of_enorm_sq hT).sub (tendsto_of_enorm_sq ht')).sub ((hQ ω).const_mul (1 / 2))
    exact ((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp h
  exact lint_eq_one_of_L2 (fun j => hEm (φ j)) (fun j => h1 (φ j)) ENNReal.ofReal_ne_top
    (fun j => h2 (φ j)) hlim

end QVB
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0)
    (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) (k : ℝ)
    (hβ : ∀ ω, ∫⁻ r in Icc (t : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ≤ ENNReal.ofReal k)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P = 1 :=
  DynPrincipalAgent.HJB.QVB.exp_qv_bdd S t T ht β I k hβ hI
