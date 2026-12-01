-- Prove2me | solution 1 for DynPrincipalAgent.HJB.exp_bmo_jensen_stopped
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:39:12.61115+00:00
-- url     : https://prove2.me/submissions/f670ee3a-8a4e-4506-ba72-f5a64eb8325d

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
import Theorems.hex_20.hex_5b.Thm_Peng1990_SMP_ito_condExp_increment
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

namespace DynPrincipalAgent.HJB
namespace Energy

/-- `(∫_s^T f)^{n+1} = (n+1) ∫_s^T f(r) (∫_r^T f)^n dr` for integrable `f`. -/
lemma pow_int_eq (f : ℝ → ℝ) (s T : ℝ) (hf : IntervalIntegrable f volume s T) (n : ℕ) :
    (∫ r in s..T, f r) ^ (n + 1) = (n + 1) * ∫ r in s..T, f r * (∫ u in r..T, f u) ^ n := by
  set H : ℝ → ℝ := fun x => ∫ v in s..x, f v with hHdef
  have hH : AbsolutelyContinuousOnInterval H s T :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  set C := H T with hC
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) s T :=
    (LipschitzWith.const (α := ℝ) C).lipschitzOnWith.absolutelyContinuousOnInterval
  have hF : AbsolutelyContinuousOnInterval (fun x => C - H x) s T := hc.sub hH
  have hG : ∀ k : ℕ, AbsolutelyContinuousOnInterval (fun x => (C - H x) ^ k) s T := by
    intro k
    induction k with
    | zero => simpa using (LipschitzWith.const (α := ℝ) (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    | succ k ih => simpa [pow_succ] using ih.fun_mul hF
  have key := (hG (n + 1)).integral_deriv_eq_sub
  have hd : ∀ᵐ x, x ∈ uIoc s T → deriv (fun x => (C - H x) ^ (n + 1)) x =
      -((n + 1) * (f x * (C - H x) ^ n)) := by
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hxm
    have : HasDerivAt (fun x => (C - H x) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (C - H x) ^ (n + 1 - 1) * (0 - f x)) x :=
      ((hasDerivAt_const x C).sub (hx (uIoc_subset_uIcc hxm) s (by simp))).pow (n + 1)
    rw [this.deriv]
    push_cast
    ring
  rw [intervalIntegral.integral_congr_ae hd, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at key
  have hCH : ∀ x ∈ uIcc s T, C - H x = ∫ u in x..T, f u := by
    intro x hx
    simp only [hC, hHdef]
    exact intervalIntegral.integral_interval_sub_left hf (hf.mono_set (uIcc_subset_uIcc_left hx))
  have hint : ∫ r in s..T, f r * (C - H r) ^ n = ∫ r in s..T, f r * (∫ u in r..T, f u) ^ n :=
    intervalIntegral.integral_congr fun x hx => by simp only [hCH x hx]
  have hs : C - H s = ∫ u in s..T, f u := hCH s (by simp)
  rw [← hC, sub_self, zero_pow (by omega), zero_sub, hs, hint] at key
  linarith

lemma lint_Icc_eq {h : ℝ → ℝ≥0∞} (hm : Measurable h) {s T : ℝ} (hfin : ∫⁻ r in Icc s T, h r ≠ ⊤)
    {a b : ℝ} (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫⁻ r in Icc a b, h r = ENNReal.ofReal (∫ r in a..b, (h r).toReal) := by
  have hfin' : ∫⁻ r in Icc a b, h r ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (lintegral_mono_set (Icc_subset_Icc ha hb))
  have hlt : ∀ᵐ r ∂(volume.restrict (Icc a b)), h r < ⊤ := ae_lt_top hm hfin'
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin')
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  refine lintegral_congr_ae ?_
  filter_upwards [hlt] with r hr
  exact (ENNReal.ofReal_toReal hr.ne).symm

/-- The identity `(∫_s^T h)^{n+1} = (n+1) ∫_s^T h(r) (∫_r^T h)^n dr` for lower integrals. -/
lemma pow_lint_eq {h : ℝ → ℝ≥0∞} (hm : Measurable h) {s T : ℝ} (hsT : s ≤ T)
    (hfin : ∫⁻ r in Icc s T, h r ≠ ⊤) (n : ℕ) :
    (∫⁻ r in Icc s T, h r) ^ (n + 1) =
      (n + 1) * ∫⁻ r in Icc s T, h r * (∫⁻ u in Icc r T, h u) ^ n := by
  set f : ℝ → ℝ := fun r => (h r).toReal with hfdef
  have hfi : IntegrableOn f (Icc s T) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have hfii : IntervalIntegrable f volume s T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsT).2 hfi
  have hF : ContinuousOn (fun x => ∫ u in x..T, f u) (Icc s T) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (a := s) (b := T)
      (f := f) (by rwa [uIcc_of_le hsT])
    rwa [uIcc_of_le hsT] at this
  have hg : IntegrableOn (fun r => f r * (∫ u in r..T, f u) ^ n) (Icc s T) :=
    hfi.mul_continuousOn (hF.pow n) isCompact_Icc
  have hlt : ∀ᵐ r ∂(volume.restrict (Icc s T)), h r < ⊤ := ae_lt_top hm hfin
  have hR : ∫⁻ r in Icc s T, h r * (∫⁻ u in Icc r T, h u) ^ n =
      ENNReal.ofReal (∫ r in s..T, f r * (∫ u in r..T, f u) ^ n) := by
    rw [intervalIntegral.integral_of_le hsT, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hg]
    · refine lintegral_congr_ae ?_
      filter_upwards [hlt, ae_restrict_mem measurableSet_Icc] with r hr hrI
      rw [lint_Icc_eq hm hfin hrI.1 hrI.2 le_rfl, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_pow (intervalIntegral.integral_nonneg hrI.2 fun _ _ => ENNReal.toReal_nonneg),
        ENNReal.ofReal_toReal hr.ne]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hrI
      exact mul_nonneg ENNReal.toReal_nonneg
        (pow_nonneg (intervalIntegral.integral_nonneg hrI.2 fun _ _ => ENNReal.toReal_nonneg) _)
  rw [lint_Icc_eq hm hfin le_rfl hsT le_rfl,
    ← ENNReal.ofReal_pow (intervalIntegral.integral_nonneg hsT fun _ _ => ENNReal.toReal_nonneg),
    pow_int_eq f s T hfii n, hR, ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  push_cast; rfl

section Prob

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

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

/-- A bound on `∫_A Y` for all `A ∈ m` gives the same bound against every `m`-measurable weight. -/
lemma mult_of_set {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {c : ℝ≥0∞}
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y ω ∂P ≤ c * ∫⁻ ω, g ω ∂P := by
  have hle : (P.withDensity Y).trim hm ≤ (c • P).trim hm := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA),
      Measure.smul_apply, smul_eq_mul]
    exact h A hA
  calc ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hY (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y).trim hm) := (lintegral_trim hm hg).symm
    _ ≤ ∫⁻ ω, g ω ∂((c • P).trim hm) := lintegral_mono' hle le_rfl
    _ = ∫⁻ ω, g ω ∂(c • P) := lintegral_trim hm hg
    _ = c * ∫⁻ ω, g ω ∂P := lintegral_smul_measure c g

/-- The squared integrand, frozen after `T` so that it is jointly measurable. -/
noncomputable def hh (β : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ‖β (min r.toNNReal T) ω‖ₑ ^ 2

/-- The remaining energy `∫_r^T |β_u|² du`. -/
noncomputable def XX (β : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ u in Icc r T, hh β T u ω

variable {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ≥0 → Ω → ℝ}

lemma hh_meas (hβ : IsStronglyProgressive 𝓕 β) (T : ℝ≥0) :
    Measurable (fun p : ℝ × Ω => hh β T p.1 p.2) :=
  (prog_joint hβ T).measurable.enorm.pow_const 2

lemma XX_meas (hβ : IsStronglyProgressive 𝓕 β) (T : ℝ≥0) :
    Measurable (fun p : ℝ × Ω => XX β T p.1 p.2) := by
  set S : Set ((ℝ × Ω) × ℝ) := {q | q.1.1 ≤ q.2 ∧ q.2 ≤ T} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hc : Measurable (fun q : (ℝ × Ω) × ℝ => hh β T q.2 q.1.2) :=
    (hh_meas hβ T).comp (f := fun q : (ℝ × Ω) × ℝ => (q.2, q.1.2))
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hm := (hc.indicator hS).lintegral_prod_right' (ν := volume)
  have heq : ∀ p : ℝ × Ω, XX β T p.1 p.2 =
      ∫⁻ u, S.indicator (fun q : (ℝ × Ω) × ℝ => hh β T q.2 q.1.2) (p, u) := by
    intro p
    rw [XX, ← lintegral_indicator measurableSet_Icc]
    rfl
  rw [show (fun p : ℝ × Ω => XX β T p.1 p.2) = _ from funext heq]
  exact hm

lemma hh_adapted (hβ : IsStronglyProgressive 𝓕 β) (T : ℝ≥0) {r : ℝ} (hr : r ≤ T) :
    Measurable[𝓕 r.toNNReal] (hh β T r) := by
  have : hh β T r = fun ω => ‖β r.toNNReal ω‖ₑ ^ 2 := by
    funext ω; simp only [hh, min_toNNReal hr]
  rw [this]
  exact (measurable_enorm.pow_const 2).comp (hβ.stronglyAdapted r.toNNReal).measurable

lemma pow_XX (hβ : IsStronglyProgressive 𝓕 β) (T : ℝ≥0) {s : ℝ} (hsT : s ≤ T) (ω : Ω)
    (hfin : XX β T s ω ≠ ⊤) (n : ℕ) :
    XX β T s ω ^ (n + 1) = (n + 1) * ∫⁻ r in Icc s T, hh β T r ω * XX β T r ω ^ n := by
  unfold XX
  exact pow_lint_eq (h := fun u => hh β T u ω)
    (Measurable.of_uncurry_right (f := fun r ω => hh β T r ω) (hh_meas hβ T)) hsT hfin n

/-- Conditional energy moments of a BMO integrand: if `E[1_A ∫_s^T |β|²] ≤ K P(A)` for `A ∈ 𝓕_s`,
then `E[g (∫_s^T |β|²)^n] ≤ n! K^n E[g]` for every nonnegative `𝓕_s`-measurable `g`. -/
theorem moment {P : Measure Ω} (hβ : IsStronglyProgressive 𝓕 β) {t T : ℝ≥0} {K : ℝ≥0∞}
    (hK : K ≠ ⊤) [IsFiniteMeasure P]
    (hbmo : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, XX β T s ω ∂P ≤ K * P A) (n : ℕ) :
    ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ g : Ω → ℝ≥0∞, Measurable[𝓕 s] g →
      ∫⁻ ω, g ω * XX β T s ω ^ n ∂P ≤ n.factorial * K ^ n * ∫⁻ ω, g ω ∂P := by
  have hXm : ∀ r : ℝ, Measurable (XX β T r) := fun r =>
    Measurable.of_uncurry_left (f := fun r ω => XX β T r ω) (XX_meas hβ T)
  have h1 : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ g : Ω → ℝ≥0∞, Measurable[𝓕 s] g →
      ∫⁻ ω, g ω * XX β T s ω ∂P ≤ K * ∫⁻ ω, g ω ∂P :=
    fun s hts hsT g hg => mult_of_set (hXm s) (𝓕.le s) (hbmo s hts hsT) hg
  induction n with
  | zero => intro s _ _ g _; simp
  | succ n ih =>
    intro s hts hsT g hg
    have hgm : Measurable g := hg.mono (𝓕.le s) le_rfl
    -- the energy is a.s. finite
    have hfin : ∀ᵐ ω ∂P, XX β T s ω < ⊤ := by
      refine ae_lt_top (hXm s) ?_
      have := h1 s hts hsT (fun _ => 1) measurable_const
      simp only [one_mul, lintegral_const] at this
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (measure_ne_top _ _)) this
    have hsT' : (s : ℝ) ≤ T := by exact_mod_cast hsT
    have hjoint : Measurable (fun p : Ω × ℝ => g p.1 * (hh β T p.2 p.1 * XX β T p.2 p.1 ^ n)) :=
      (hgm.comp measurable_fst).mul (((hh_meas hβ T).comp measurable_swap).mul
        (((XX_meas hβ T).comp measurable_swap).pow_const n))
    have hr_meas : ∀ ω, Measurable (fun r => hh β T r ω * XX β T r ω ^ n) := fun ω =>
      (Measurable.of_uncurry_right (f := fun r ω => hh β T r ω) (hh_meas hβ T)).mul
        ((Measurable.of_uncurry_right (f := fun r ω => XX β T r ω) (XX_meas hβ T)).pow_const n)
    calc ∫⁻ ω, g ω * XX β T s ω ^ (n + 1) ∂P
        = ∫⁻ ω, (n + 1) * ∫⁻ r in Icc (s : ℝ) T, g ω * (hh β T r ω * XX β T r ω ^ n) ∂volume ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfin] with ω hω
          rw [pow_XX hβ T hsT' ω hω.ne n, lintegral_const_mul (g ω) (hr_meas ω), mul_left_comm]
      _ = (n + 1) * ∫⁻ r in Icc (s : ℝ) T, ∫⁻ ω, g ω * (hh β T r ω * XX β T r ω ^ n) ∂P := by
          rw [lintegral_const_mul' _ _ (by simp)]
          congr 1
          exact lintegral_lintegral_swap (f := fun ω r => g ω * (hh β T r ω * XX β T r ω ^ n))
            hjoint.aemeasurable
      _ ≤ (n + 1) * ∫⁻ r in Icc (s : ℝ) T, n.factorial * K ^ n * ∫⁻ ω, g ω * hh β T r ω ∂P := by
          refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc fun r hr => ?_)
          have hr0 : 0 ≤ r := le_trans s.2 hr.1
          have hsr : s ≤ r.toNNReal := Real.le_toNNReal_iff_coe_le hr0 |>.2 hr.1
          have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
          have hgr : Measurable[𝓕 r.toNNReal] (fun ω => g ω * hh β T r ω) :=
            (hg.mono (𝓕.mono hsr) le_rfl).mul (hh_adapted hβ T hr.2)
          have := ih r.toNNReal (le_trans hts hsr) hrT _ hgr
          rw [Real.coe_toNNReal r hr0] at this
          simpa only [mul_assoc] using this
      _ = (n + 1) * (n.factorial * K ^ n * ∫⁻ ω, g ω * XX β T s ω ∂P) := by
          rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_ne_top, ENNReal.pow_ne_top hK])]
          congr 2
          rw [lintegral_lintegral_swap (f := fun r ω => g ω * hh β T r ω) (((hgm.comp measurable_snd).mul
            (hh_meas hβ T)).aemeasurable)]
          refine lintegral_congr fun ω => ?_
          exact lintegral_const_mul (g ω) (f := fun u => hh β T u ω)
            (Measurable.of_uncurry_right (f := fun r ω => hh β T r ω) (hh_meas hβ T))
      _ ≤ (n + 1) * (n.factorial * K ^ n * (K * ∫⁻ ω, g ω ∂P)) := by
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (h1 s hts hsT g hg))
      _ = (n + 1).factorial * K ^ (n + 1) * ∫⁻ ω, g ω ∂P := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast; ring

lemma XX_eq (T : ℝ≥0) (s : ℝ) (ω : Ω) :
    XX β T s ω = ∫⁻ r in Icc s T, ‖β r.toNNReal ω‖ₑ ^ 2 :=
  setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [hh, min_toNNReal hr.2]

theorem bmo_moments {P : Measure Ω} [IsFiniteMeasure P] (hβ : IsStronglyProgressive 𝓕 β)
    (t T : ℝ≥0) (K : ℝ)
    (hK : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K * P A)
    (n : ℕ) (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, (∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume) ^ n ∂P
      ≤ n.factorial * ENNReal.ofReal K ^ n * P A := by
  have hbmo : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, XX β T s ω ∂P ≤ ENNReal.ofReal K * P A := by
    intro s hts hsT A hA
    simp only [XX_eq]
    exact hK s hts hsT A hA
  have hg : Measurable[𝓕 s] (A.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hA
  have := moment hβ ENNReal.ofReal_ne_top hbmo n s hts hsT _ hg
  have hA' : MeasurableSet A := 𝓕.le s _ hA
  simp only [XX_eq] at this
  rw [← lintegral_indicator hA']
  convert this using 1
  · congr 1; funext ω
    by_cases h : ω ∈ A <;> simp [indicator, h]
  · rw [lintegral_indicator hA', setLIntegral_const, one_mul]

lemma exp_le_tsum (ε : ℝ) (hε : 0 ≤ ε) (x : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (ε * x.toReal)) ≤
      ∑' n : ℕ, ENNReal.ofReal ε ^ n * x ^ n / n.factorial := by
  by_cases hx : x = ⊤
  · subst hx
    simp only [ENNReal.toReal_top, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
    simp
  · have hxr : 0 ≤ ε * x.toReal := mul_nonneg hε ENNReal.toReal_nonneg
    rw [congr_fun Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial _)]
    refine le_of_eq (tsum_congr fun n => ?_)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hxr, ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul hε, ENNReal.ofReal_toReal hx, mul_pow]

/-- The John–Nirenberg (energy) inequality for BMO integrands. -/
theorem bmo_jn {P : Measure Ω} [IsFiniteMeasure P] (hβ : IsStronglyProgressive 𝓕 β)
    (t T : ℝ≥0) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K * P A)
    (ε : ℝ) (hε : 0 ≤ ε) (hεK : ε * K < 1)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (ε * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂P
      ≤ ENNReal.ofReal (1 - ε * K)⁻¹ * P A := by
  set X : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 with hXdef
  have hXm : Measurable X := by
    have : X = fun ω => XX β T s ω := funext fun ω => (XX_eq T s ω).symm
    rw [this]
    exact Measurable.of_uncurry_left (f := fun r ω => XX β T r ω) (XX_meas hβ T)
  have hint : ∀ ω, ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2 = (X ω).toReal := by
    intro ω
    have hm : AEStronglyMeasurable (fun r : ℝ => (β r.toNNReal ω) ^ 2)
        (volume.restrict (Icc (s : ℝ) T)) := by
      have h0 : Measurable (fun r : ℝ => (β (min r.toNNReal T) ω) ^ 2) :=
        (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => β (min r.toNNReal T) ω)
          (prog_joint hβ T).measurable).pow_const 2
      refine h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => ?_))
      simp only [min_toNNReal hr.2]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => sq_nonneg _) hm]
    congr 1
    refine lintegral_congr fun r => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (ε * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂P
      ≤ ∫⁻ ω in A, ∑' n : ℕ, ENNReal.ofReal ε ^ n * X ω ^ n / n.factorial ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [hint ω]
        exact exp_le_tsum ε hε (X ω)
    _ = ∑' n : ℕ, ENNReal.ofReal ε ^ n / n.factorial * ∫⁻ ω in A, X ω ^ n ∂P := by
        rw [lintegral_tsum fun n => ((hXm.pow_const n).const_mul _).div_const _ |>.aemeasurable]
        refine tsum_congr fun n => ?_
        simp_rw [div_eq_mul_inv]
        rw [← lintegral_const_mul _ (hXm.pow_const n)]
        refine lintegral_congr fun ω => ?_
        ring
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal ε * ENNReal.ofReal K) ^ n * P A := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hmom := bmo_moments hβ t T K hK n s hts hsT A hA
        calc ENNReal.ofReal ε ^ n / n.factorial * ∫⁻ ω in A, X ω ^ n ∂P
            ≤ ENNReal.ofReal ε ^ n / n.factorial * (n.factorial * ENNReal.ofReal K ^ n * P A) := by
              gcongr
          _ = (ENNReal.ofReal ε * ENNReal.ofReal K) ^ n * P A := by
              rw [ENNReal.div_eq_inv_mul, mul_pow]
              have hf : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
              have hf' : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
              calc (↑n.factorial)⁻¹ * ENNReal.ofReal ε ^ n * (↑n.factorial * ENNReal.ofReal K ^ n * P A)
                  = ((↑n.factorial)⁻¹ * ↑n.factorial) * (ENNReal.ofReal ε ^ n * ENNReal.ofReal K ^ n * P A) := by ring
                _ = ENNReal.ofReal ε ^ n * ENNReal.ofReal K ^ n * P A := by
                    rw [ENNReal.inv_mul_cancel hf hf', one_mul]
    _ = ENNReal.ofReal (1 - ε * K)⁻¹ * P A := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← ENNReal.ofReal_mul hε,
          ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (mul_nonneg hε hK0)]

end Prob

end Energy
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace Jensen

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma ofReal_int_le {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
  calc ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun ω => le_max_left _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun ω => le_max_right _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
        congr 1; funext ω
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]; exact max_eq_left (by positivity)

lemma energy_meas {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (a s : ℝ≥0) :
    StronglyMeasurable[𝓕 s] (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) := by
  have he : Measurable[borel ℝ |>.prod (𝓕 s), Subtype.instMeasurableSpace.prod (𝓕 s)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal s, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic s),
        p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd
  have hj : StronglyMeasurable[borel ℝ |>.prod (𝓕 s)]
      (fun p : ℝ × Ω => (G (min p.1.toNNReal s) p.2) ^ 2) :=
    ((hG s).comp_measurable he).pow 2
  have hi : StronglyMeasurable[𝓕 s]
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) := by
    let _ : MeasurableSpace Ω := 𝓕 s
    exact StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Icc (a : ℝ) s)) hj
  have heq : (fun ω => ∫ r in Icc (a : ℝ) s, (G r.toNNReal ω) ^ 2) =
      (fun ω => ∫ r in Icc (a : ℝ) s, (G (min r.toNNReal s) ω) ^ 2) :=
    funext fun ω => setIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [Energy.min_toNNReal hr.2]
  rw [heq]; exact hi

lemma int_eq_toReal {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (T : ℝ≥0) (a : ℝ) (ω : Ω) :
    ∫ r in Icc a T, (G r.toNNReal ω) ^ 2 = (Energy.XX G T a ω).toReal := by
  have hm : AEStronglyMeasurable (fun r : ℝ => (G r.toNNReal ω) ^ 2) (volume.restrict (Icc a T)) := by
    have h0 : Measurable (fun r : ℝ => (G (min r.toNNReal T) ω) ^ 2) :=
      (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => G (min r.toNNReal T) ω)
        (Energy.prog_joint hG T).measurable).pow_const 2
    refine h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun r hr => ?_))
    simp only [Energy.min_toNNReal hr.2]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => sq_nonneg _) hm, Energy.XX_eq]
  congr 1
  refine lintegral_congr fun r => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

lemma integrableOn_sq {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (T : ℝ≥0) (a : ℝ) (ω : Ω) (hfin : Energy.XX G T a ω < ⊤) :
    IntegrableOn (fun r : ℝ => (G r.toNNReal ω) ^ 2) (Icc a T) := by
  have h0 : Measurable (fun r : ℝ => (G (min r.toNNReal T) ω) ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => G (min r.toNNReal T) ω)
      (Energy.prog_joint hG T).measurable).pow_const 2
  refine ⟨h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun r hr => ?_)), ?_⟩
  · simp only [Energy.min_toNNReal hr.2]
  · rw [Energy.XX_eq] at hfin
    simpa [HasFiniteIntegral, enorm_pow] using hfin

theorem core (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (G I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I) (K : ℝ) (hK0 : 0 ≤ K)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, Energy.XX G T s ω ∂S.P ≤ ENNReal.ofReal K * S.P A)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[S.filt t s] A) :
    ENNReal.ofReal (Real.exp (-(K / 2))) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I s ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) s, (G r.toNNReal ω) ^ 2)) ∂S.P ≤
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (G r.toNNReal ω) ^ 2)) ∂S.P := by
  have := S.isProb
  set P := S.P with hP
  set 𝓕 := S.filt t with h𝓕
  have hGp : IsStronglyProgressive 𝓕 G := hI.1.1
  have hIa : StronglyAdapted 𝓕 I := hI.2.1
  have hB := ZeroJ.stdBrownian S
  have hI' : IsItoIntegral (brownianFiltration hB) S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) G I :=
    ZeroJ.isItoIntegral_mono (fun u => ZeroJ.filt_le S t u) hI
  have hIint : ∀ u ≤ T, Integrable (I u) P := fun u hu =>
    (Peng1990.SMP.ito_memLp (j := 0) hB hI' hu).integrable one_le_two
  have hA' : MeasurableSet A := (𝓕.le s) _ hA
  have hXm : ∀ a : ℝ, Measurable (Energy.XX G T a) := fun a =>
    Measurable.of_uncurry_left (f := fun r ω => Energy.XX G T r ω) (Energy.XX_meas hGp T)
  -- notation
  set Es : Ω → ℝ := fun ω => ∫ r in Icc (t : ℝ) s, (G r.toNNReal ω) ^ 2 with hEs
  set E2 : Ω → ℝ := fun ω => ∫ r in Icc (s : ℝ) T, (G r.toNNReal ω) ^ 2 with hE2
  set Ys : Ω → ℝ := fun ω => I s ω - I t ω - (1 / 2) * Es ω with hYs
  set D : Ω → ℝ := fun ω => I T ω - I s ω with hD
  have hEsm : StronglyMeasurable[𝓕 s] Es := energy_meas hGp t s
  have hYsm : Measurable[𝓕 s] Ys :=
    (((hIa s).measurable.sub ((hIa t).measurable.mono (𝓕.mono hts) le_rfl)).sub
      (measurable_const.mul hEsm.measurable))
  have hDint : Integrable D P := (hIint T le_rfl).sub (hIint s hsT)
  -- the energy after `s` is integrable
  have hE2eq : ∀ ω, E2 ω = (Energy.XX G T s ω).toReal := fun ω => int_eq_toReal hGp T s ω
  have hX2fin : ∫⁻ ω, Energy.XX G T s ω ∂P ≠ ⊤ := by
    have h0 := hβ s hts hsT univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h0
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h0
  have hE2int : Integrable E2 P := by
    rw [show E2 = fun ω => (Energy.XX G T s ω).toReal from funext hE2eq]
    exact integrable_toReal_of_lintegral_ne_top (hXm s).aemeasurable hX2fin
  -- splitting the energy
  have hsplit : ∀ᵐ ω ∂P, ∫ r in Icc (t : ℝ) T, (G r.toNNReal ω) ^ 2 = Es ω + E2 ω := by
    have hXt : ∫⁻ ω, Energy.XX G T t ω ∂P ≠ ⊤ := by
      have h0 := hβ t le_rfl ht univ MeasurableSet.univ
      rw [Measure.restrict_univ] at h0
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h0
    filter_upwards [ae_lt_top (hXm t) hXt] with ω hω
    have hint := integrableOn_sq hGp T t ω hω
    have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
    have hsT' : (s : ℝ) ≤ T := by exact_mod_cast hsT
    have hdisj : AEDisjoint volume (Icc (t : ℝ) s) (Icc (s : ℝ) T) := by
      refine measure_mono_null (fun x hx => ?_) (measure_singleton (s : ℝ))
      exact mem_singleton_iff.2 (le_antisymm hx.1.2 hx.2.1)
    rw [← Icc_union_Icc_eq_Icc hts' hsT', integral_union_ae hdisj
      measurableSet_Icc.nullMeasurableSet (hint.mono_set (Icc_subset_Icc le_rfl hsT'))
      (hint.mono_set (Icc_subset_Icc hts' le_rfl))]
  have hn : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-(K / 2))) *
      ∫⁻ ω in A, ENNReal.ofReal (min (Real.exp (Ys ω)) n) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (G r.toNNReal ω) ^ 2)) ∂P := by
    intro n
    set W : Ω → ℝ := A.indicator (fun ω => min (Real.exp (Ys ω)) n) with hW
    have hWm : Measurable[𝓕 s] W :=
      ((Real.measurable_exp.comp hYsm).min measurable_const).indicator hA
    have hW0 : ∀ ω, 0 ≤ W ω := fun ω => by
      simp only [hW, indicator]
      split_ifs
      · exact le_min (Real.exp_pos _).le (Nat.cast_nonneg n)
      · exact le_rfl
    have hWn : ∀ ω, W ω ≤ n := fun ω => by
      simp only [hW, indicator]
      split_ifs
      · exact min_le_right _ _
      · exact Nat.cast_nonneg n
    have hWb : ∀ᵐ ω ∂P, ‖W ω‖ ≤ n := ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW0 ω)]; exact hWn ω
    have hWsm : StronglyMeasurable[𝓕 s] W := hWm.stronglyMeasurable
    have hWae : AEStronglyMeasurable W P := (hWsm.mono (𝓕.le s)).aestronglyMeasurable
    have hWint : Integrable W P := Integrable.of_bound hWae n hWb
    have hWDi : Integrable (fun ω => W ω * D ω) P := hDint.bdd_mul hWae hWb
    have hWEi : Integrable (fun ω => W ω * E2 ω) P := hE2int.bdd_mul hWae hWb
    -- the martingale term vanishes
    have hWD : ∫ ω, W ω * D ω ∂P = 0 := by
      have hce := Peng1990.SMP.ito_condExp_increment (j := 0) hB hI' hsT le_rfl
      have hpull := condExp_stronglyMeasurable_mul_of_bound ((brownianFiltration hB).le s)
        (hWsm.mono (ZeroJ.filt_le S t s)) hDint (n : ℝ) hWb
      calc ∫ ω, W ω * D ω ∂P = ∫ ω, (P[W * D | brownianFiltration hB s]) ω ∂P :=
            (integral_condExp _).symm
        _ = ∫ ω, (W * P[D | brownianFiltration hB s]) ω ∂P := integral_congr_ae hpull
        _ = ∫ _ : Ω, (0 : ℝ) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [hce] with ω hω
            simp only [Pi.mul_apply, hD]
            rw [hω]; simp
        _ = 0 := integral_zero _ _
    -- the BMO term
    have hWE : ∫ ω, W ω * E2 ω ∂P ≤ K * ∫ ω, W ω ∂P := by
      have hmult := Energy.mult_of_set (hXm s) (𝓕.le s) (hβ s hts hsT)
        (g := fun ω => ENNReal.ofReal (W ω)) (ENNReal.measurable_ofReal.comp hWm)
      have h1 : ENNReal.ofReal (∫ ω, W ω * E2 ω ∂P) ≤ ENNReal.ofReal (K * ∫ ω, W ω ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hWEi (ae_of_all _ fun ω => mul_nonneg (hW0 ω)
          (by rw [hE2eq]; exact ENNReal.toReal_nonneg)), ENNReal.ofReal_mul hK0,
          ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hW0)]
        refine le_trans (lintegral_mono fun ω => ?_) hmult
        rw [ENNReal.ofReal_mul (hW0 ω), hE2eq]
        exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 (integral_nonneg hW0))).1 h1
    -- the Jensen-type pointwise bound
    set g : Ω → ℝ := fun ω => Real.exp (-(K / 2)) * (W ω * (1 + K / 2 + (D ω - (1 / 2) * E2 ω)))
      with hg
    have hgint : Integrable g P := by
      refine Integrable.const_mul ?_ _
      exact ((integrable_const _).add (hDint.sub (hE2int.const_mul _))).bdd_mul hWae hWb
    have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (g ω) ≤ A.indicator (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (G r.toNNReal ω) ^ 2))) ω := by
      filter_upwards [hsplit] with ω hω
      by_cases hωA : ω ∈ A
      · rw [indicator_of_mem hωA]
        refine ENNReal.ofReal_le_ofReal ?_
        have hWω : W ω = min (Real.exp (Ys ω)) n := by simp only [hW, indicator_of_mem hωA]
        have hexp : I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (G r.toNNReal ω) ^ 2 =
            Ys ω + (D ω - (1 / 2) * E2 ω) := by
          rw [hω]; simp only [hYs, hD]; ring
        rw [hexp, Real.exp_add]
        set x := D ω - (1 / 2) * E2 ω
        have h1 : Real.exp (-(K / 2)) * (1 + K / 2 + x) ≤ Real.exp x := by
          have h := Real.add_one_le_exp (x + K / 2)
          rw [Real.exp_add] at h
          have hpos := Real.exp_pos (-(K / 2))
          calc Real.exp (-(K / 2)) * (1 + K / 2 + x)
              ≤ Real.exp (-(K / 2)) * (Real.exp x * Real.exp (K / 2)) := by gcongr; linarith
            _ = Real.exp x := by
                rw [mul_comm (Real.exp x), ← mul_assoc, ← Real.exp_add]; simp
        calc g ω = W ω * (Real.exp (-(K / 2)) * (1 + K / 2 + x)) := by simp only [hg]; ring
          _ ≤ W ω * Real.exp x := mul_le_mul_of_nonneg_left h1 (hW0 ω)
          _ ≤ Real.exp (Ys ω) * Real.exp x :=
              mul_le_mul_of_nonneg_right (by rw [hWω]; exact min_le_left _ _) (Real.exp_pos _).le
      · rw [indicator_of_notMem hωA]
        have : W ω = 0 := by simp only [hW, indicator_of_notMem hωA]
        simp [hg, this]
    have hint_g : Real.exp (-(K / 2)) * ∫ ω, W ω ∂P ≤ ∫ ω, g ω ∂P := by
      have e : ∫ ω, g ω ∂P = Real.exp (-(K / 2)) * ((1 + K / 2) * ∫ ω, W ω ∂P +
          ∫ ω, W ω * D ω ∂P - (1 / 2) * ∫ ω, W ω * E2 ω ∂P) := by
        simp only [hg]
        rw [integral_const_mul]
        congr 1
        rw [show (fun ω => W ω * (1 + K / 2 + (D ω - (1 / 2) * E2 ω))) =
            fun ω => (1 + K / 2) * W ω + W ω * D ω - (1 / 2) * (W ω * E2 ω) from
            funext fun ω => by ring]
        rw [integral_sub (f := fun ω => (1 + K / 2) * W ω + W ω * D ω)
          (g := fun ω => (1 / 2) * (W ω * E2 ω)) ((hWint.const_mul _).add hWDi) (hWEi.const_mul _),
          integral_add (f := fun ω => (1 + K / 2) * W ω) (g := fun ω => W ω * D ω)
          (hWint.const_mul _) hWDi, integral_const_mul, integral_const_mul]
      rw [e, hWD]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hWnn : 0 ≤ ∫ ω, W ω ∂P := integral_nonneg hW0
      linarith
    have hWlint : ENNReal.ofReal (∫ ω, W ω ∂P) =
        ∫⁻ ω in A, ENNReal.ofReal (min (Real.exp (Ys ω)) n) ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hW0), ← lintegral_indicator hA']
      congr 1; funext ω
      by_cases hωA : ω ∈ A
      · simp only [hW, indicator_of_mem hωA]
      · simp only [hW, indicator_of_notMem hωA, ENNReal.ofReal_zero]
    calc ENNReal.ofReal (Real.exp (-(K / 2))) *
          ∫⁻ ω in A, ENNReal.ofReal (min (Real.exp (Ys ω)) n) ∂P
        = ENNReal.ofReal (Real.exp (-(K / 2)) * ∫ ω, W ω ∂P) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hWlint]
      _ ≤ ENNReal.ofReal (∫ ω, g ω ∂P) := ENNReal.ofReal_le_ofReal hint_g
      _ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := ofReal_int_le hgint
      _ ≤ ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (Real.exp
          (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (G r.toNNReal ω) ^ 2))) ω ∂P :=
          lintegral_mono_ae hpt
      _ = _ := lintegral_indicator hA' _
  -- let the truncation level go to infinity
  have hmono : ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Ys ω)) ∂P =
      ⨆ n : ℕ, ∫⁻ ω in A, ENNReal.ofReal (min (Real.exp (Ys ω)) n) ∂P := by
    rw [← lintegral_iSup (f := fun (n : ℕ) ω => ENNReal.ofReal (min (Real.exp (Ys ω)) n))
      (fun n => ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp (hYsm.mono (𝓕.le s) le_rfl)).min measurable_const))
      (fun n m hnm ω => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hnm)))]
    congr 1; funext ω
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp (Ys ω))
    exact le_iSup_of_le n (le_of_eq (by rw [min_eq_left hn]))
  show ENNReal.ofReal (Real.exp (-(K / 2))) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Ys ω)) ∂P ≤ _
  rw [hmono, ENNReal.mul_iSup]
  exact iSup_le hn

lemma startAt_eq_of_le (t : ℝ≥0) (β : ℝ≥0 → Ω → ℝ) {a : ℝ≥0} (ha : t ≤ a) {r : ℝ}
    (hr : (a : ℝ) ≤ r) (ω : Ω) : startAt t β r.toNNReal ω = β r.toNNReal ω := by
  have : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans a.2 hr)).2 (le_trans (by exact_mod_cast ha) hr)
  simp [startAt, this]

theorem exp_bmo_jensen (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[S.filt t s] A) :
    ENNReal.ofReal (Real.exp (-(K / 2))) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I s ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2)) ∂S.P ≤
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P := by
  have hGi : ∀ (b : ℝ) ω, ∫ r in Icc (t : ℝ) b, (β r.toNNReal ω) ^ 2 =
      ∫ r in Icc (t : ℝ) b, (startAt t β r.toNNReal ω) ^ 2 := fun b ω =>
    setIntegral_congr_fun measurableSet_Icc fun r hr => by
      rw [startAt_eq_of_le t β le_rfl hr.1 ω]
  have hβG : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, Energy.XX (startAt t β) T s ω ∂S.P ≤ ENNReal.ofReal K * S.P A := by
    intro s hts hsT A hA
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hβ s hts hsT A hA)
    rw [Energy.XX_eq]
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by
      rw [startAt_eq_of_le t β hts hr.1 ω]
  have := core S t T ht (startAt t β) I hI K hK0 hβG s hts hsT A hA
  simp only [← hGi] at this
  exact this

end Jensen
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopJ

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The BMO Jensen domination at a stopping time with finitely many values. -/
theorem jensen_stopped (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, t ≤ τ ω ∧ τ ω ≤ T) (hfin : (range τ).Finite)
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] (A ∩ {ω | τ ω = s})) :
    ENNReal.ofReal (Real.exp (-(K / 2))) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I (τ ω) ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) (τ ω), (β r.toNNReal ω) ^ 2)) ∂S.P ≤
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P := by
  set F := hfin.toFinset with hF
  have hAeq : A = ⋃ s ∈ F, A ∩ {ω | τ ω = s} := by
    ext ω
    simp only [hF, Finite.mem_toFinset, mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_range,
      exists_prop]
    exact ⟨fun h => ⟨τ ω, ⟨ω, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  have hdisj : PairwiseDisjoint (↑F) (fun s => A ∩ {ω | τ ω = s}) := by
    intro s _ s' _ hss'
    refine Set.disjoint_left.2 fun ω h1 h2 => hss' ?_
    exact h1.2.symm.trans h2.2
  have hmeas : ∀ s ∈ F, MeasurableSet (A ∩ {ω | τ ω = s}) := fun s _ => (S.filt t).le s _ (hA s)
  rw [hAeq, lintegral_biUnion_finset hdisj hmeas, lintegral_biUnion_finset hdisj hmeas,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hs' : s ∈ range τ := by simpa [hF] using hs
  obtain ⟨ω₀, rfl⟩ := hs'
  have heq : ∫⁻ ω in A ∩ {ω | τ ω = τ ω₀}, ENNReal.ofReal (Real.exp
      (I (τ ω) ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) (τ ω), (β r.toNNReal ω) ^ 2)) ∂S.P =
      ∫⁻ ω in A ∩ {ω | τ ω = τ ω₀}, ENNReal.ofReal (Real.exp
      (I (τ ω₀) ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) (τ ω₀), (β r.toNNReal ω) ^ 2)) ∂S.P :=
    setLIntegral_congr_fun (hmeas _ hs) fun ω hω => by rw [hω.2]
  rw [heq]
  exact Jensen.exp_bmo_jensen S t T ht β I K hK0 hβ hI (τ ω₀) (hτ ω₀).1 (hτ ω₀).2 _ (hA _)

end StopJ
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (β I : ℝ≥0 → Ω → ℝ) (K : ℝ) (hK0 : 0 ≤ K)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, t ≤ τ ω ∧ τ ω ≤ T) (hfin : (range τ).Finite)
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] (A ∩ {ω | τ ω = s})) :
    ENNReal.ofReal (Real.exp (-(K / 2))) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I (τ ω) ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) (τ ω), (β r.toNNReal ω) ^ 2)) ∂S.P ≤
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P :=
  DynPrincipalAgent.HJB.StopJ.jensen_stopped S t T ht β I K hK0 hβ hI τ hτ hfin A hA
