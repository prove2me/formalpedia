-- Prove2me | solution 1 for DynPrincipalAgent.HJB.girsanov_bmo_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:53:35.157733+00:00
-- url     : https://prove2.me/submissions/95f8fc45-99a6-428c-a57e-a6d7ea4e61b3

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_53.hex_1f.Thm_DynPrincipalAgent_HJB_exp_bmo_unit_mean
import Theorems.hex_59.hex_66.Thm_DynPrincipalAgent_HJB_exp_bmo_energy
import Theorems.hex_7d.hex_9d.Thm_Peng1990_SMP_ito_add
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace Gir

section Paths
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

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

lemma path_aesm {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) (a : ℝ) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => u r.toNNReal ω) (volume.restrict (Icc a T)) := by
  have h1 : StronglyMeasurable (fun r : ℝ => u (min r.toNNReal T) ω) :=
    (prog_joint hu T).comp_measurable (measurable_id.prodMk measurable_const)
  refine h1.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr => by simp only [min_toNNReal hr.2]

/-- A progressive process with `E ∫ₐᵀ |u|² < ∞` has a.s. square-integrable paths on `[a, T]`. -/
lemma ae_lintegral_lt_top {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) (T : ℝ≥0) (a : ℝ)
    (hfin : ∫⁻ ω, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤ := by
  have hm : Measurable (fun ω => ∫⁻ r in Icc a T, ‖u (min r.toNNReal T) ω‖ₑ ^ 2 ∂volume) := by
    have := ((prog_joint hu T).measurable.enorm.pow_const 2)
    exact (this.comp measurable_swap).lintegral_prod_right'
  have heq : ∀ ω, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume =
      ∫⁻ r in Icc a T, ‖u (min r.toNNReal T) ω‖ₑ ^ 2 ∂volume := fun ω =>
    setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  simp_rw [heq] at hfin ⊢
  exact ae_lt_top hm hfin

lemma memLp_path {u : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a : ℝ} {ω : Ω}
    (hm : AEStronglyMeasurable (fun r : ℝ => u r.toNNReal ω) (volume.restrict (Icc a T)))
    (hfin : ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤) :
    MemLp (fun r : ℝ => u r.toNNReal ω) 2 (volume.restrict (Icc a T)) := by
  refine ⟨hm, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simpa using hfin

end Paths

section Aux
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma startAt_eq {t : ℝ≥0} (u : ℝ≥0 → Ω → ℝ) {r : ℝ} (hr : (t:ℝ) ≤ r) (ω : Ω) :
    startAt t u r.toNNReal ω = u r.toNNReal ω := by
  have : t ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal r (le_trans (NNReal.coe_nonneg t) hr)]; exact hr
  simp [startAt, this]

lemma meas_pathInt {𝓕 : Filtration ℝ≥0 mΩ} {u v : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) (hv : IsStronglyProgressive 𝓕 v) (T : ℝ≥0) (a : ℝ)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    StronglyMeasurable (fun ω => ∫ r in Icc a T, F (u r.toNNReal ω, v r.toNNReal ω)) := by
  have hj : StronglyMeasurable (fun p : ℝ × Ω =>
      F (u (min p.1.toNNReal T) p.2, v (min p.1.toNNReal T) p.2)) :=
    hF.comp_stronglyMeasurable ((prog_joint hu T).prodMk (prog_joint hv T))
  have h2 := hj.integral_prod_left' (μ := volume.restrict (Icc a T))
  convert h2 using 1
  funext ω
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  simp only [min_toNNReal hr.2]

lemma int_of_lint {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤) : Integrable f P :=
  ⟨hf, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).2 (lt_top_iff_ne_top.2 h1)⟩

lemma int_eq_one {P : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = 1) :
    Integrable f P ∧ ∫ ω, f ω ∂P = 1 := by
  refine ⟨int_of_lint hf h0 (by rw [h1]; exact ENNReal.one_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hf, h1]
  simp

lemma zero_of_quad {E D : ℝ} (h : ∀ l : ℝ, l * E ≤ l ^ 2 * D) : E = 0 := by
  set L := |D| + 1 with hL
  have hLpos : 0 < L := by positivity
  have hDL : D ≤ L := by rw [hL]; linarith [le_abs_self D]
  have := h (E / (2 * L))
  have h1 : (E / (2 * L)) ^ 2 * D ≤ (E / (2 * L)) ^ 2 * L :=
    mul_le_mul_of_nonneg_left hDL (sq_nonneg _)
  have h2 : E / (2 * L) * E = 2 * ((E / (2 * L)) ^ 2 * L) := by field_simp
  have h3 : 0 ≤ (E / (2 * L)) ^ 2 * L := by positivity
  have h4 : (E / (2 * L)) ^ 2 * L = 0 := by linarith
  have h5 : (E / (2 * L)) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact h
    · linarith
  have : E / (2 * L) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h5
  rcases div_eq_zero_iff.1 this with h | h
  · exact h
  · linarith

lemma enorm_sq_le {x y K l : ℝ} (h : |x| ≤ K * |y|) :
    ‖x + l * y‖ₑ ^ 2 ≤ ENNReal.ofReal ((|K| + |l|) ^ 2) * ‖y‖ₑ ^ 2 := by
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : |x + l * y| ≤ (|K| + |l|) * |y| := by
    calc |x + l * y| ≤ |x| + |l * y| := abs_add_le _ _
      _ ≤ K * |y| + |l| * |y| := by rw [abs_mul]; linarith
      _ ≤ (|K| + |l|) * |y| := by nlinarith [le_abs_self K, abs_nonneg y]
  calc |x + l * y| ^ 2 ≤ ((|K| + |l|) * |y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (|K| + |l|) ^ 2 * |y| ^ 2 := by ring

end Aux

theorem girsanov {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0)
    (ht : t ≤ T) (Z α J I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω, |α r ω| ≤ K * |Z r ω|)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I) :
    IsProbabilityMeasure (S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) ∧
    Integrable (fun ω => J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)
      (S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) ∧
    ∫ ω, (J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)
      ∂(S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) = 0 := by
  have := S.isProb
  set P := S.P
  have ht0 : (0:ℝ) ≤ t := NNReal.coe_nonneg t
  -- the three path functionals
  set a : Ω → ℝ := fun ω => I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2
    with ha
  set b : Ω → ℝ := fun ω => J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω
    with hb
  set c : Ω → ℝ := fun ω => (1 / 2) * ∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2 with hc
  have hc0 : ∀ ω, 0 ≤ c ω := fun ω => mul_nonneg (by norm_num)
    (setIntegral_nonneg measurableSet_Icc fun r _ => sq_nonneg _)
  -- measurability
  have hZp := hJ.1.1
  have hαp := hI.1.1
  have hIm : ∀ s, StronglyMeasurable (I s) := fun s => (hI.2.1 s).mono ((S.filt t).le s)
  have hJm : ∀ s, StronglyMeasurable (J s) := fun s => (hJ.2.1 s).mono ((S.filt t).le s)
  have hαα : StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2) := by
    have := meas_pathInt hαp hαp T t (fun p => p.1 ^ 2) (by fun_prop)
    convert this using 1; funext ω
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [startAt_eq α hr.1]
  have hZα : StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω) := by
    have := meas_pathInt hZp hαp T t (fun p => p.1 * p.2) (by fun_prop)
    convert this using 1; funext ω
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [startAt_eq α hr.1, startAt_eq Z hr.1]
  have hZZ : StronglyMeasurable (fun ω => ∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2) := by
    have := meas_pathInt hZp hZp T t (fun p => p.1 ^ 2) (by fun_prop)
    convert this using 1; funext ω
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [startAt_eq Z hr.1]
  have ham : StronglyMeasurable a := ((hIm T).sub (hIm t)).sub (hαα.const_mul _)
  have hbm : StronglyMeasurable b := ((hJm T).sub (hJm t)).sub hZα
  have hcm : StronglyMeasurable c := hZZ.const_mul _
  -- a.s. square integrability of the paths
  have hZfin : ∀ᵐ ω ∂P, ∫⁻ r in Icc (t:ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤ := by
    have h1 := hZ t le_rfl ht Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h1
    have h2 : ∫⁻ ω, ∫⁻ r in Icc (t:ℝ) T, ‖startAt t Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _))
        (le_trans (le_of_eq ?_) h1)
      refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      rw [startAt_eq Z hr.1]
    filter_upwards [ae_lintegral_lt_top hZp T t h2] with ω hω
    refine lt_of_le_of_lt (le_of_eq ?_) hω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    rw [startAt_eq Z hr.1]
  have hpath : ∀ᵐ ω ∂P, MemLp (fun r : ℝ => Z r.toNNReal ω) 2 (volume.restrict (Icc (t:ℝ) T)) ∧
      MemLp (fun r : ℝ => α r.toNNReal ω) 2 (volume.restrict (Icc (t:ℝ) T)) := by
    filter_upwards [hZfin] with ω hω
    have hZm : AEStronglyMeasurable (fun r : ℝ => Z r.toNNReal ω) (volume.restrict (Icc (t:ℝ) T)) :=
      (path_aesm hZp T t ω).congr ((ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun r hr => startAt_eq Z hr.1 ω))
    have hαm : AEStronglyMeasurable (fun r : ℝ => α r.toNNReal ω) (volume.restrict (Icc (t:ℝ) T)) :=
      (path_aesm hαp T t ω).congr ((ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun r hr => startAt_eq α hr.1 ω))
    have hZL := memLp_path hZm hω
    refine ⟨hZL, ?_⟩
    refine (hZL.const_mul K).of_le hαm ((ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun r hr => ?_))
    have hr0 : (0:ℝ) ≤ r := le_trans ht0 hr.1
    have h1 : t ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1
    have h2 : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact le_trans (hαZ _ h1 h2 ω) (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))
  -- the perturbed exponents
  have hfam : ∀ l : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω + l * b ω - l ^ 2 * c ω)) ∂P = 1 := by
    intro l
    have hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
        ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω + l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
          ≤ ENNReal.ofReal ((|K| + |l|) ^ 2 * K) * P A := by
      intro s h1 h2 A hA
      calc ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω + l * Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
          ≤ ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T,
              ENNReal.ofReal ((|K| + |l|) ^ 2) * ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
            refine lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc fun r hr => ?_
            have hr0 : (0:ℝ) ≤ r := le_trans (NNReal.coe_nonneg s) hr.1
            have hs1 : t ≤ r.toNNReal := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]
              exact le_trans (by exact_mod_cast h1) hr.1
            exact enorm_sq_le (hαZ _ hs1 (Real.toNNReal_le_iff_le_coe.2 hr.2) ω)
        _ = ENNReal.ofReal ((|K| + |l|) ^ 2) *
              ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal ((|K| + |l|) ^ 2) * (ENNReal.ofReal K * P A) := by
            gcongr; exact hZ s h1 h2 A hA
        _ = ENNReal.ofReal ((|K| + |l|) ^ 2 * K) * P A := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hIl : IsItoIntegral (S.filt t) P T S.B
        (startAt t (fun s ω => α s ω + l * Z s ω)) (fun s ω => I s ω + l * J s ω) := by
      have h := Peng1990.SMP.ito_add S.meas hI (Peng1990.SMP.ito_smul hJ l)
      convert h using 1
      funext s ω
      simp only [startAt]
      split_ifs <;> simp
    have h1 := exp_bmo_unit_mean S t T ht (fun s ω => α s ω + l * Z s ω)
      (fun s ω => I s ω + l * J s ω) ((|K| + |l|) ^ 2 * K) hβ hIl
    rw [← h1]
    refine lintegral_congr_ae ?_
    filter_upwards [hpath] with ω ⟨hZL, hαL⟩
    have i1 := hαL.integrable_sq
    have i2 : Integrable (fun r : ℝ => Z r.toNNReal ω * α r.toNNReal ω)
        (volume.restrict (Icc (t:ℝ) T)) := hZL.integrable_mul hαL
    have i3 := hZL.integrable_sq
    have e1 : ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω + l * Z r.toNNReal ω) ^ 2 =
        (∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2) +
          2 * l * (∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω) +
          l ^ 2 * ∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2 := by
      have hf : (fun r : ℝ => (α r.toNNReal ω + l * Z r.toNNReal ω) ^ 2) = fun r =>
          ((α r.toNNReal ω) ^ 2 + (2 * l) * (Z r.toNNReal ω * α r.toNNReal ω)) +
            l ^ 2 * (Z r.toNNReal ω) ^ 2 := by funext r; ring
      have j1 : Integrable (fun r : ℝ => (α r.toNNReal ω) ^ 2 + (2 * l) *
          (Z r.toNNReal ω * α r.toNNReal ω)) (volume.restrict (Icc (t:ℝ) T)) := i1.add (i2.const_mul _)
      have j2 : Integrable (fun r : ℝ => (2 * l) * (Z r.toNNReal ω * α r.toNNReal ω))
          (volume.restrict (Icc (t:ℝ) T)) := i2.const_mul _
      have j3 : Integrable (fun r : ℝ => l ^ 2 * (Z r.toNNReal ω) ^ 2)
          (volume.restrict (Icc (t:ℝ) T)) := i3.const_mul _
      rw [hf, integral_add j1 j3, integral_add i1 j2, integral_const_mul, integral_const_mul]
    have key : a ω + l * b ω - l ^ 2 * c ω = I T ω + l * J T ω - (I t ω + l * J t ω) -
        1 / 2 * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω + l * Z r.toNNReal ω) ^ 2 := by
      rw [e1]; simp only [ha, hb, hc]; ring
    rw [key]
  -- K2: finiteness of E[e^a c]
  have hK2 := exp_bmo_energy S t T ht Z α I K hZ hJ.1 hαZ hI
  have hac_fin : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) * c ω) ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hK2.ne (lintegral_mono_ae ?_)
    filter_upwards [hpath] with ω ⟨hZL, _⟩
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    have : ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume =
        ENNReal.ofReal (∫ r in Icc (t : ℝ) T, (Z r.toNNReal ω) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hZL.integrable_sq
        (Filter.Eventually.of_forall fun r => sq_nonneg _)]
      refine lintegral_congr fun r => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [this]
    apply ENNReal.ofReal_le_ofReal
    simp only [hc]
    have := setIntegral_nonneg (μ := volume) measurableSet_Icc
      (fun r (_ : r ∈ Icc (t:ℝ) T) => sq_nonneg (Z r.toNNReal ω))
    linarith
  -- integrability facts under P
  have hexpm : ∀ l : ℝ, StronglyMeasurable (fun ω => Real.exp (a ω + l * b ω - l ^ 2 * c ω)) :=
    fun l => (ham.add (hbm.const_mul l) |>.sub (hcm.const_mul _)).comp_measurable
      measurable_id |> fun h => Real.continuous_exp.comp_stronglyMeasurable h
  have hexp : ∀ l : ℝ, Integrable (fun ω => Real.exp (a ω + l * b ω - l ^ 2 * c ω)) P ∧
      ∫ ω, Real.exp (a ω + l * b ω - l ^ 2 * c ω) ∂P = 1 :=
    fun l => int_eq_one (hexpm l).aestronglyMeasurable (fun _ => (Real.exp_pos _).le) (hfam l)
  have hea : Integrable (fun ω => Real.exp (a ω)) P := by
    have := (hexp 0).1; simpa using this
  have hec : Integrable (fun ω => Real.exp (a ω) * c ω) P :=
    int_of_lint ((Real.continuous_exp.comp_stronglyMeasurable ham).mul hcm).aestronglyMeasurable
      (fun ω => mul_nonneg (Real.exp_pos _).le (hc0 ω)) hac_fin
  have heb : Integrable (fun ω => Real.exp (a ω) * b ω) P := by
    refine Integrable.mono' (((hexp 1).1.add (hexp (-1)).1).add hec)
      ((Real.continuous_exp.comp_stronglyMeasurable ham).mul hbm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have e1 := Real.add_one_le_exp (b ω - c ω)
    have e2 := Real.add_one_le_exp (-b ω - c ω)
    have ea := Real.exp_pos (a ω)
    have q1 : Real.exp (a ω + 1 * b ω - 1 ^ 2 * c ω) = Real.exp (a ω) * Real.exp (b ω - c ω) := by
      rw [← Real.exp_add]; ring_nf
    have q2 : Real.exp (a ω + (-1) * b ω - (-1) ^ 2 * c ω) =
        Real.exp (a ω) * Real.exp (-b ω - c ω) := by
      rw [← Real.exp_add]; ring_nf
    simp only [Pi.add_apply, q1, q2, Real.norm_eq_abs, abs_mul, abs_of_pos ea]
    have hc' := hc0 ω
    rcases le_total 0 (b ω) with hb0 | hb0
    · rw [abs_of_nonneg hb0]; nlinarith [mul_le_mul_of_nonneg_left e1 ea.le,
        mul_nonneg ea.le (Real.exp_pos (-b ω - c ω)).le]
    · rw [abs_of_nonpos hb0]; nlinarith [mul_le_mul_of_nonneg_left e2 ea.le,
        mul_nonneg ea.le (Real.exp_pos (b ω - c ω)).le]
  -- the measure change
  set ρ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (a ω)) with hρ
  have hρm : Measurable ρ := (Real.continuous_exp.comp_stronglyMeasurable ham).measurable.ennreal_ofReal
  have hρlt : ∀ᵐ ω ∂P, ρ ω < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hρr : ∀ ω, (ρ ω).toReal = Real.exp (a ω) := fun ω => ENNReal.toReal_ofReal (Real.exp_pos _).le
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := hfam 0; simpa using this
  · rw [integrable_withDensity_iff hρm hρlt]
    simp only [hρr]
    exact heb.congr (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  · rw [integral_withDensity_eq_integral_toReal_smul hρm hρlt]
    simp only [hρr, smul_eq_mul]
    apply zero_of_quad (D := ∫ ω, Real.exp (a ω) * c ω ∂P)
    intro l
    have hle : ∫ ω, Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω) ∂P ≤ 1 := by
      refine le_trans (integral_mono ((hea.add (heb.const_mul l)).sub (hec.const_mul (l ^ 2)) |>.congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.add_apply, Pi.sub_apply]; ring))
        (hexp l).1 fun ω => ?_) (le_of_eq (hexp l).2)
      have := Real.add_one_le_exp (l * b ω - l ^ 2 * c ω)
      have ea := Real.exp_pos (a ω)
      calc Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω)
          ≤ Real.exp (a ω) * Real.exp (l * b ω - l ^ 2 * c ω) := by
            apply mul_le_mul_of_nonneg_left _ ea.le; linarith
        _ = Real.exp (a ω + l * b ω - l ^ 2 * c ω) := by rw [← Real.exp_add]; ring_nf
    have h0 : ∫ ω, Real.exp (a ω) ∂P = 1 := by have := (hexp 0).2; simpa using this
    have heq : ∫ ω, Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω) ∂P =
        ∫ ω, Real.exp (a ω) ∂P + l * ∫ ω, Real.exp (a ω) * b ω ∂P -
          l ^ 2 * ∫ ω, Real.exp (a ω) * c ω ∂P := by
      have j1 : Integrable (fun ω => Real.exp (a ω) + l * (Real.exp (a ω) * b ω)) P :=
        hea.add (heb.const_mul l)
      have j2 : Integrable (fun ω => l * (Real.exp (a ω) * b ω)) P := heb.const_mul l
      have j3 : Integrable (fun ω => l ^ 2 * (Real.exp (a ω) * c ω)) P := hec.const_mul _
      rw [show (fun ω => Real.exp (a ω) * (1 + l * b ω - l ^ 2 * c ω)) = fun ω =>
          (Real.exp (a ω) + l * (Real.exp (a ω) * b ω)) - l ^ 2 * (Real.exp (a ω) * c ω) from by
            funext ω; ring,
        integral_sub j1 j3, integral_add hea j2, integral_const_mul, integral_const_mul]
    rw [h0] at heq
    have h2 : ∫ ω, b ω * Real.exp (a ω) ∂P = ∫ ω, Real.exp (a ω) * b ω ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
    simp only [hb] at h2 ⊢
    rw [show (fun ω => Real.exp (a ω) * (J T ω - J t ω -
        ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)) = fun ω => Real.exp (a ω) * b ω from rfl]
    linarith

end Gir
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0)
    (ht : t ≤ T) (Z α J I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω, |α r ω| ≤ K * |Z r ω|)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I) :
    IsProbabilityMeasure (S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) ∧
    Integrable (fun ω => J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)
      (S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) ∧
    ∫ ω, (J T ω - J t ω - ∫ r in Icc (t : ℝ) T, Z r.toNNReal ω * α r.toNNReal ω)
      ∂(S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) = 0 :=
  DynPrincipalAgent.HJB.Gir.girsanov S t T ht Z α J I K hZ hαZ hJ hI
