-- Prove2me | solution 1 for Peng1990.SMP.semimart_congr_coeff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:23:35.079832+00:00
-- url     : https://prove2.me/submissions/ad557f2f-73e9-4a90-b1bc-e5c0416e980f

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_5b.hex_2a.Thm_Peng1990_SMP_ito_add_B
import Theorems.hex_20.hex_5b.Thm_Peng1990_SMP_ito_condExp_increment
import Theorems.hex_b7.hex_3b.Thm_Peng1990_SMP_ito_congr_integrand
import Theorems.hex_d9.hex_b6.Thm_Peng1990_SMP_ito_isometry
import Theorems.hex_83.hex_c2.Thm_Peng1990_SMP_ito_memLp
import Theorems.hex_78.hex_fd.Thm_Peng1990_SMP_ito_moment
import Theorems.hex_50.hex_0b.Thm_Peng1990_SMP_ito_moment_memLp
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_17.hex_7f.Thm_Peng1990_SMP_ito_zero_at_zero

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP.Semimart

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem lintegral_pow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ≥0∞) (hf : AEMeasurable f μ) (m : ℕ) (hm : 1 ≤ m) :
    (∫⁻ a, f a ∂μ) ^ m ≤ μ Set.univ ^ (m - 1) * ∫⁻ a, f a ^ m ∂μ := by
  rcases Nat.lt_or_ge 1 m with h | h
  · have hpq : (m : ℝ).HolderConjugate ((m : ℝ) / (m - 1)) := by
      have : (1 : ℝ) < m := by exact_mod_cast h
      exact Real.HolderConjugate.conjExponent this
    have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf aemeasurable_const (g := fun _ => 1)
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at key
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    calc (∫⁻ a, f a ∂μ) ^ m ≤ ((∫⁻ a, f a ^ (m : ℝ) ∂μ) ^ (1 / (m : ℝ)) *
          μ Set.univ ^ (1 / ((m : ℝ) / (m - 1)))) ^ m := by gcongr
      _ = μ Set.univ ^ (m - 1) * ∫⁻ a, f a ^ m ∂μ := by
        rw [mul_pow, mul_comm]
        congr 1
        · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          have : 1 / ((m : ℝ) / (m - 1)) * m = ((m - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]; field_simp; simp
          rw [this, ENNReal.rpow_natCast]
        · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hm0,
            ENNReal.rpow_one]
          simp_rw [← ENNReal.rpow_natCast]
  · have : m = 1 := by omega
    subst this; simp

theorem memLp_nat_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (m : ℕ) (hm : 1 ≤ m) (h : ∫⁻ a, ‖f a‖ₑ ^ m ∂μ < ⊤) :
    MemLp f m μ := by
  refine ⟨hf, ?_⟩
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hm0 (by simp)]
  simpa [ENNReal.rpow_natCast] using h

theorem lintegral_lt_top_of_memLp_nat {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (m : ℕ) (hm : 1 ≤ m) (h : MemLp f m μ) :
    ∫⁻ a, ‖f a‖ₑ ^ m ∂μ < ⊤ := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hm0 (by simp)).1 h.2
  simpa [ENNReal.rpow_natCast] using this

theorem prog_sm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) (T : ℝ≥0) :
    ∃ g : ℝ × Ω → E, StronglyMeasurable g ∧ ∀ r ω, r ≤ (T : ℝ) → g (r, ω) = X r.toNNReal ω := by
  refine ⟨fun q => X (min q.1.toNNReal T) q.2, ?_, ?_⟩
  · have h := hX T
    let φ : ℝ × Ω → Set.Iic T × Ω := fun q => (⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩, q.2)
    have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 T)) φ := by
      apply Measurable.prodMk
      · exact ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
      · exact measurable_snd.mono le_rfl (𝓕.le T)
    exact h.comp_measurable hφ
  · intro r ω hr
    simp only
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)]

theorem ae_fst_mem {ν : Measure Ω} [SFinite ν] (t : ℝ) :
    ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod ν), q.1 ∈ Set.Icc (0 : ℝ) t := by
  have : (volume.restrict (Set.Icc (0 : ℝ) t)).prod ν =
      ((volume : Measure ℝ).prod ν).restrict (Set.Icc 0 t ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [this]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq using hq.1

theorem prog_aesm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) (ν : Measure Ω) [SFinite ν] (t : ℝ≥0) :
    AEStronglyMeasurable (fun q : ℝ × Ω => X q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod ν) := by
  obtain ⟨g, hg, hgX⟩ := prog_sm hX t
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_fst_mem (ν := ν) (t : ℝ)] with q hq
  exact hgX q.1 q.2 hq.2

theorem lmF_memLp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {m : ℕ} (hm : 1 ≤ m) {φ : ℝ≥0 → Ω → ℝ} (h : LmF 𝓕 P T m φ) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => φ q.1.toNNReal q.2) m
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
  refine memLp_nat_of_lintegral (prog_aesm h.1 P t) m hm ?_
  have hae := (prog_aesm h.1 P t).enorm.pow_const m
  rw [lintegral_prod_symm _ hae]
  refine lt_of_le_of_lt ?_ h.2
  refine lintegral_mono fun ω => ?_
  exact lintegral_mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht))

noncomputable def dI (a : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  ∫ r in Set.Icc (0 : ℝ) s, a r.toNNReal ω

theorem dI_sm {𝓕 : Filtration ℝ≥0 mΩ} {a : ℝ≥0 → Ω → ℝ} (ha : IsStronglyProgressive 𝓕 a)
    (t : ℝ≥0) :
    ∃ G : ℝ × Ω → ℝ, StronglyMeasurable G ∧ ∀ s ω, s ≤ (t : ℝ) → G (s, ω) = dI a s ω := by
  obtain ⟨g, hg, hga⟩ := prog_sm ha t
  let F : (ℝ × Ω) × ℝ → ℝ := fun x => if 0 ≤ x.2 ∧ x.2 ≤ x.1.1 then g (x.2, x.1.2) else 0
  have hF : StronglyMeasurable F := by
    refine StronglyMeasurable.ite ?_ (hg.comp_measurable (measurable_snd.prodMk
      measurable_fst.snd)) stronglyMeasurable_const
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  refine ⟨fun x => ∫ r, F (x, r), hF.integral_prod_right', ?_⟩
  intro s ω hs
  have : (fun r => F ((s, ω), r)) = Set.indicator (Set.Icc 0 s) (fun r => g (r, ω)) := by
    funext r; simp [F, Set.indicator_apply, Set.mem_Icc]
  simp only [this, integral_indicator measurableSet_Icc, dI]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  exact hga r ω (hr.2.trans hs)

theorem enorm_dI_le (a : ℝ≥0 → Ω → ℝ) {s t : ℝ} (hst : s ≤ t) (ω : Ω) :
    ‖dI a s ω‖ₑ ≤ ∫⁻ r in Set.Icc (0 : ℝ) t, ‖a r.toNNReal ω‖ₑ :=
  (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono_set (Set.Icc_subset_Icc le_rfl hst))

theorem aemeas_section {𝓕 : Filtration ℝ≥0 mΩ} {a : ℝ≥0 → Ω → ℝ}
    (ha : IsStronglyProgressive 𝓕 a) (t : ℝ≥0) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => a r.toNNReal ω) (volume.restrict (Set.Icc (0 : ℝ) t)) := by
  obtain ⟨g, hg, hga⟩ := prog_sm ha t
  refine (hg.comp_measurable (measurable_id.prodMk (measurable_const : Measurable fun _ : ℝ => ω))).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact hga r ω hr.2

theorem lintegral_dI_pow_le {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a : ℝ≥0 → Ω → ℝ}
    (ha : IsStronglyProgressive 𝓕 a) {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) (hm : 1 ≤ m) :
    ∫⁻ ω, ‖dI a s ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal t ^ (m - 1) *
      ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) t, ‖a r.toNNReal ω‖ₑ ^ m ∂volume ∂P := by
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun ω => ?_
  calc ‖dI a s ω‖ₑ ^ m ≤ (∫⁻ r in Set.Icc (0 : ℝ) t, ‖a r.toNNReal ω‖ₑ) ^ m := by
        gcongr; exact enorm_dI_le a (by exact_mod_cast hst) ω
    _ ≤ _ := by
      have := lintegral_pow_le (volume.restrict (Set.Icc (0 : ℝ) t))
        (fun r => ‖a r.toNNReal ω‖ₑ) (aemeas_section ha t ω).enorm m hm
      simpa [Real.volume_Icc] using this

theorem dI_memLp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {a : ℝ≥0 → Ω → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (ha : LmF 𝓕 P T m a) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (dI a t) m P := by
  obtain ⟨G, hG, hGa⟩ := dI_sm ha.1 t
  have hsm : AEStronglyMeasurable (dI a t) P := by
    refine (hG.comp_measurable ((measurable_const : Measurable fun _ : Ω => (t : ℝ)).prodMk measurable_id)).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω => ?_)
    exact hGa t ω le_rfl
  refine memLp_nat_of_lintegral hsm m hm ?_
  refine lt_of_le_of_lt (lintegral_dI_pow_le ha.1 ht m hm) ?_
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ha.2

theorem lintegral_dI_pow_le_T {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {a : ℝ≥0 → Ω → ℝ} (ha : IsStronglyProgressive 𝓕 a) {t : ℝ≥0} (ht : t ≤ T) (m : ℕ)
    (hm : 1 ≤ m) :
    ∫⁻ ω, ‖dI a t ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal T ^ (m - 1) *
      ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ‖a r.toNNReal ω‖ₑ ^ m ∂volume ∂P :=
  lintegral_dI_pow_le ha ht m hm

theorem eLpNorm_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (m : ℕ) (hm : 1 ≤ m) {C : ℝ≥0∞} (h : ∫⁻ a, ‖f a‖ₑ ^ m ∂μ ≤ C) :
    eLpNorm f m μ ≤ C ^ (1 / (m : ℝ)) := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hm0 (by simp)]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  gcongr

theorem lintegral_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (m : ℕ) (hm : 1 ≤ m) {C : ℝ≥0∞} (h : eLpNorm f m μ ≤ C) :
    ∫⁻ a, ‖f a‖ₑ ^ m ∂μ ≤ C ^ m := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hm0 (by simp)] at h
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast] at h
  have hm' : m ≠ 0 := by omega
  calc ∫⁻ a, ‖f a‖ₑ ^ m ∂μ = ((∫⁻ a, ‖f a‖ₑ ^ m ∂μ) ^ (1 / (m : ℝ))) ^ m := by
        rw [one_div, ENNReal.rpow_inv_natCast_pow hm']
    _ ≤ C ^ m := by gcongr

theorem lmF_of_memLp {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {m : ℕ} (hm : 1 ≤ m) {φ : ℝ≥0 → Ω → ℝ} (hp : IsStronglyProgressive 𝓕 φ)
    (h : MemLp (fun q : ℝ × Ω => φ q.1.toNNReal q.2) m
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P)) : LmF 𝓕 P T m φ := by
  refine ⟨hp, ?_⟩
  have h2 := lintegral_lt_top_of_memLp_nat m hm h
  rwa [lintegral_prod_symm _ ((prog_aesm hp P T).enorm.pow_const m)] at h2

theorem L2F_lincomb {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {a b : ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 P T a) (hb : L2F 𝓕 P T b) (c : ℝ) :
    L2F 𝓕 P T (fun s ω => a s ω + c * b s ω) := by
  have hp : IsStronglyProgressive 𝓕 (fun s ω => a s ω + c * b s ω) :=
    fun i => (ha.1 i).add ((hb.1 i).const_mul c)
  have := lmF_of_memLp (m := 2) (by norm_num) hp
    (((lmF_memLp (m := 2) (by norm_num) ha le_rfl)).add
      ((lmF_memLp (m := 2) (by norm_num) hb le_rfl).const_mul c))
  exact this

theorem L2F_neg {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {a : ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 P T a) : L2F 𝓕 P T (fun s ω => - a s ω) := by
  have hp : IsStronglyProgressive 𝓕 (fun s ω => - a s ω) := fun i => (ha.1 i).neg
  exact lmF_of_memLp (m := 2) (by norm_num) hp
    ((lmF_memLp (m := 2) (by norm_num) ha le_rfl).neg)

theorem L2F_ae_integrableOn {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ≥0} {a : ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 P T a) {t : ℝ} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ => a s.toNNReal ω) (Set.Icc 0 t) := by
  have hi := (lmF_memLp (m := 2) (by norm_num) ha le_rfl).integrable (by norm_num)
  filter_upwards [hi.prod_left_ae] with ω hω
  exact IntegrableOn.mono_set (t := Set.Icc 0 (T : ℝ)) hω (Set.Icc_subset_Icc le_rfl ht)

theorem ae_swap_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : α × β → Prop}
    (h : ∀ᵐ q ∂μ.prod ν, p q) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) := by
  have h2 : ∀ᵐ q ∂ν.prod μ, p q.swap :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h2

theorem rpow_inv_le_one_add {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    x ^ (1 / (k : ℝ)) ≤ 1 + x := by
  have hk1 : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h (by positivity : (0:ℝ) ≤ 1 / (k : ℝ)); linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le hk1
    rw [Real.rpow_one] at this; linarith

theorem lintegral_enorm_pow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {m : ℕ} (hm : m ≠ 0) (hf : MemLp f m μ) :
    ∫⁻ a, ‖f a‖ₑ ^ m ∂μ = ENNReal.ofReal (∫ a, ‖f a‖ ^ m ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow hm)
    (Eventually.of_forall fun _ => by positivity)]
  congr 1; funext a
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem ito_eLpNorm_bound (hB : IsStdBrownian P B) {T : ℝ≥0} {j : Fin d}
    {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J) (k : ℕ)
    (hk : 1 ≤ k) (hH : LmF (brownianFiltration hB) P T (2 * k) H) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ≤ T, eLpNorm (J t) ((2 * k : ℕ) : ℝ≥0∞) P ≤ C := by
  have hm : 1 ≤ 2 * k := by omega
  have hF := (lmF_memLp hm hH le_rfl).integrable_norm_pow (by omega)
  set h : ℝ → ℝ := fun s => 1 + ∫ ω, |H s.toNNReal ω| ^ (2 * k) ∂P with h_def
  have hh : IntegrableOn h (Set.Icc (0 : ℝ) T) := by
    refine (integrable_const (1 : ℝ)).add ?_
    have := hF.integral_prod_left
    simpa [Real.norm_eq_abs] using this
  set R := ∫ s in Set.Icc (0 : ℝ) T, h s
  refine ⟨ENNReal.ofReal ((momC k * R) ^ k) ^ (1 / ((2 * k : ℕ) : ℝ)),
    ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top, fun t ht => ?_⟩
  have hmem := ito_moment_memLp hB hJ k hk hH ht
  refine eLpNorm_le_of_lintegral_le (2 * k) hm ?_
  rw [lintegral_enorm_pow_eq (by omega) hmem]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmom := ito_moment hB hJ k hk hH ht
  have hf_le : ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, |H s.toNNReal ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ))
      ≤ R := by
    calc _ ≤ ∫ s in Set.Icc (0 : ℝ) t, h s := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity)
            (hh.mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht)))
            (Eventually.of_forall fun s => ?_)
          exact rpow_inv_le_one_add (integral_nonneg fun ω => by positivity) hk
      _ ≤ R := by
          refine setIntegral_mono_set hh (Eventually.of_forall fun s => ?_)
            (Eventually.of_forall (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht)))
          have : 0 ≤ ∫ ω, |H s.toNNReal ω| ^ (2 * k) ∂P := integral_nonneg fun ω => by positivity
          simp only [Pi.zero_apply, h_def]; linarith
  have hC0 : 0 ≤ momC k := by unfold momC; positivity
  have h1 : (∫ ω, |J t ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ)) ≤ momC k * R :=
    hmom.trans (mul_le_mul_of_nonneg_left hf_le hC0)
  have hI0 : 0 ≤ ∫ ω, |J t ω| ^ (2 * k) ∂P := integral_nonneg fun ω => by positivity
  have hk0 : k ≠ 0 := by omega
  calc ∫ ω, ‖J t ω‖ ^ (2 * k) ∂P = ∫ ω, |J t ω| ^ (2 * k) ∂P := by simp [Real.norm_eq_abs]
    _ = ((∫ ω, |J t ω| ^ (2 * k) ∂P) ^ (1 / (k : ℝ))) ^ k := by
        rw [one_div, Real.rpow_inv_natCast_pow hI0 hk0]
    _ ≤ (momC k * R) ^ k := by gcongr

end Peng1990.SMP.Semimart

namespace Peng1990.SMP.Semimart

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem lintegral_lt_top_of_memLp2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : MemLp f 2 μ) : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ < ⊤ :=
  lintegral_lt_top_of_memLp_nat 2 (by norm_num) (by simpa using h)

theorem memLp2_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  simpa using memLp_nat_of_lintegral hf 2 (by norm_num) h

theorem L2F_memLp2 {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [SFinite Q] {T : ℝ≥0}
    {a : ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 Q T a) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => a q.1.toNNReal q.2) 2
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := by
  simpa using lmF_memLp (m := 2) (by norm_num) ha ht

theorem momBdd_memLp2 {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q] {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyProgressive 𝓕 X) (hm : MomBdd Q T 2 X) {t : ℝ≥0}
    (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => X q.1.toNNReal q.2) 2
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := by
  have hb : ∫⁻ q, ‖X q.1.toNNReal q.2‖ₑ ^ 2 ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q)
      < ⊤ := by
    rw [lintegral_prod _ ((prog_aesm hX Q t).enorm.pow_const 2)]
    calc _ ≤ ∫⁻ s, (⨆ r ≤ T, ∫⁻ ω, ‖X r ω‖ₑ ^ 2 ∂Q) ∂(volume.restrict (Set.Icc (0 : ℝ) t)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact le_iSup₂ (f := fun r (_ : r ≤ T) => ∫⁻ ω, ‖X r ω‖ₑ ^ 2 ∂Q) s.toNNReal
            (Real.toNNReal_le_iff_le_coe.2 (hs.2.trans (by exact_mod_cast ht)))
      _ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top hm (by simp)
  exact memLp2_of_lintegral (prog_aesm hX Q t) hb

theorem dI_memLp_prod {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q] {T : ℝ≥0}
    {a : ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 Q T a) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (fun q : ℝ × Ω => dI a q.1 q.2) 2 ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := by
  obtain ⟨G, hG, hGa⟩ := dI_sm ha.1 t
  have hsm : AEStronglyMeasurable (fun q : ℝ × Ω => dI a q.1 q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := by
    refine hG.aestronglyMeasurable.congr ?_
    filter_upwards [ae_fst_mem (ν := Q) (t : ℝ)] with q hq
    exact hGa q.1 q.2 hq.2
  refine memLp2_of_lintegral hsm ?_
  rw [lintegral_prod _ (hsm.enorm.pow_const 2)]
  calc _ ≤ ∫⁻ s, ENNReal.ofReal t ^ (2 - 1) *
        ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) t, ‖a r.toNNReal ω‖ₑ ^ 2 ∂volume ∂Q
          ∂(volume.restrict (Set.Icc (0 : ℝ) t)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have := lintegral_dI_pow_le (P := Q) ha.1 (s := s.toNNReal) (t := t)
          (Real.toNNReal_le_iff_le_coe.2 hs.2) 2 (by norm_num)
        rw [Real.coe_toNNReal s hs.1] at this
        exact this
    _ < ⊤ := by
        rw [lintegral_const]
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ?_) (by simp)
        refine lt_of_le_of_lt ?_ ha.2
        exact lintegral_mono fun ω =>
          lintegral_mono_set (Set.Icc_subset_Icc le_rfl (by exact_mod_cast ht))

theorem orth {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q] {Z U V : Ω → ℝ}
    {s : ℝ≥0} (hZ : StronglyMeasurable[𝓕 s] Z) (hZ2 : MemLp Z 2 Q) (hU : MemLp U 2 Q)
    (hV : MemLp V 2 Q) (hc : Q[fun ω => U ω - V ω | 𝓕 s] =ᵐ[Q] 0) :
    ∫ ω, Z ω * U ω ∂Q = ∫ ω, Z ω * V ω ∂Q := by
  have hUV : MemLp (fun ω => U ω - V ω) 2 Q := hU.sub hV
  have hi : Integrable (Z * fun ω => U ω - V ω) Q := hZ2.integrable_mul hUV
  have h1 := condExp_mul_of_stronglyMeasurable_left hZ hi (hUV.integrable (by norm_num))
  have h3 : (Z * Q[fun ω => U ω - V ω | 𝓕 s]) =ᵐ[Q] 0 := by
    filter_upwards [hc] with ω hω
    simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢
    rw [hω, mul_zero]
  have h2 : ∫ ω, (Z * fun ω => U ω - V ω) ω ∂Q = 0 := by
    rw [← integral_condExp (f := Z * fun ω => U ω - V ω) (𝓕.le s), integral_congr_ae h1,
      integral_congr_ae h3]
    simp
  have i1 : Integrable (fun ω => Z ω * U ω) Q := hZ2.integrable_mul hU
  have i2 : Integrable (fun ω => Z ω * V ω) Q := hZ2.integrable_mul hV
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  simpa [mul_sub] using h2

theorem ito_sum_mart {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsStdBrownian P B) {T : ℝ≥0} {γ J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ j, IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (γ j) (J j))
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    P[fun ω => (∑ j, J j t ω) - ∑ j, J j s ω | brownianFiltration hB s] =ᵐ[P] 0 := by
  have e : (fun ω => (∑ j, J j t ω) - ∑ j, J j s ω) = ∑ j, (fun ω => J j t ω - J j s ω) := by
    funext ω; simp [Finset.sum_apply, Finset.sum_sub_distrib]
  rw [e]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ω => J j t ω - J j s ω) P := fun j _ =>
    ((ito_memLp hB (hJ j) ht).sub (ito_memLp hB (hJ j) (hst.trans ht))).integrable (by norm_num)
  refine (condExp_finsetSum hint _).trans ?_
  have h : ∀ j, P[fun ω => J j t ω - J j s ω | brownianFiltration hB s] =ᵐ[P] 0 :=
    fun j => ito_condExp_increment hB (hJ j) hst ht
  filter_upwards [ae_all_iff.2 h] with ω hω
  simp only [Finset.sum_apply, Pi.zero_apply] at hω ⊢
  exact Finset.sum_eq_zero fun j _ => hω j

theorem drift_mart {𝓕 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q] {T : ℝ≥0}
    {a : ℝ≥0 → Ω → ℝ} (ha : L2F 𝓕 Q T a) {N : ℝ≥0 → Ω → ℝ}
    (hN2 : ∀ t ≤ T, MemLp (N t) 2 Q)
    (hNc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → Q[fun ω => N t ω - N s ω | 𝓕 s] =ᵐ[Q] 0)
    {t : ℝ≥0} (ht : t ≤ T) {Ñ : ℝ × Ω → ℝ}
    (hÑ : MemLp Ñ 2 ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q))
    (hÑN : ∀ s : ℝ≥0, s ≤ t → ∀ᵐ ω ∂Q, Ñ ((s : ℝ), ω) = N s ω) :
    ∫ ω, dI a t ω * N t ω ∂Q =
      ∫ q, a q.1.toNNReal q.2 * Ñ q ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := by
  have ha2 := L2F_memLp2 ha ht
  have hNt : MemLp (fun q : ℝ × Ω => N t q.2) 2
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) :=
    (hN2 t ht).comp_snd (volume.restrict (Set.Icc (0 : ℝ) t))
  have hi1 : Integrable (fun q : ℝ × Ω => a q.1.toNNReal q.2 * N t q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := ha2.integrable_mul hNt
  have hi2 : Integrable (fun q : ℝ × Ω => a q.1.toNNReal q.2 * Ñ q)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := ha2.integrable_mul hÑ
  have step1 : ∫ ω, dI a t ω * N t ω ∂Q =
      ∫ q, a q.1.toNNReal q.2 * N t q.2 ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod Q) := by
    rw [integral_prod_symm (fun q : ℝ × Ω => a q.1.toNNReal q.2 * N t q.2) hi1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [dI]
    rw [integral_mul_const]
  rw [step1, integral_prod (fun q : ℝ × Ω => a q.1.toNNReal q.2 * N t q.2) hi1,
    integral_prod (fun q : ℝ × Ω => a q.1.toNNReal q.2 * Ñ q) hi2]
  refine integral_congr_ae ?_
  have hfin : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
      ∫⁻ ω, ‖a s.toNNReal ω‖ₑ ^ 2 ∂Q < ⊤ := by
    have h := lintegral_lt_top_of_memLp2 ha2
    rw [lintegral_prod _ (ha2.1.enorm.pow_const 2)] at h
    exact ae_lt_top' (ha2.1.enorm.pow_const 2).lintegral_prod_right' h.ne
  filter_upwards [hfin, ae_restrict_mem measurableSet_Icc] with s hs hsI
  have hrs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hsI.1
  have hrt : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hsI.2
  have hZm : StronglyMeasurable[𝓕 s.toNNReal] (a s.toNNReal) := ha.1.stronglyAdapted s.toNNReal
  have hZ2 : MemLp (a s.toNNReal) 2 Q :=
    memLp2_of_lintegral ((hZm.mono (𝓕.le _)).aestronglyMeasurable) hs
  have h1 := orth hZm hZ2 (hN2 t ht) (hN2 _ (hrt.trans ht)) (hNc _ t hrt ht)
  try dsimp only
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [hÑN _ hrt] with ω hω
  rw [← hω, hrs]

theorem prod_antideriv {f g : ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn f (Set.Icc 0 t)) (hg : IntegrableOn g (Set.Icc 0 t)) :
    (∫ r in Set.Icc 0 t, f r) * (∫ r in Set.Icc 0 t, g r) =
      ∫ s in Set.Icc 0 t, ((∫ r in Set.Icc 0 s, f r) * g s + f s * ∫ r in Set.Icc 0 s, g r) := by
  set μ := (volume : Measure ℝ).restrict (Set.Icc 0 t) with hμ
  have hfg : Integrable (fun z : ℝ × ℝ => g z.1 * f z.2) (μ.prod μ) := Integrable.mul_prod hg hf
  have hfg2 : Integrable (fun z : ℝ × ℝ => f z.1 * g z.2) (μ.prod μ) := Integrable.mul_prod hf hg
  have hanti : ∀ (h : ℝ → ℝ) (s : ℝ), s ∈ Set.Icc 0 t →
      ∫ r in Set.Icc 0 s, h r = ∫ r, Set.indicator (Set.Iic s) h r ∂μ := by
    intro h s hs
    rw [integral_indicator measurableSet_Iic, hμ, Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext r; simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hs.2⟩
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
  set φ1 : ℝ × ℝ → ℝ := fun z => Set.indicator (Set.Iic z.1) f z.2 * g z.1 with hφ1d
  set φ2 : ℝ × ℝ → ℝ := fun z => f z.1 * Set.indicator (Set.Iic z.1) g z.2 with hφ2d
  have hm1 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  have e1 : φ1 = Set.indicator {z : ℝ × ℝ | z.2 ≤ z.1} (fun z => g z.1 * f z.2) := by
    funext z; by_cases h : z.2 ≤ z.1 <;> simp [hφ1d, Set.indicator_apply, h, mul_comm]
  have e2 : φ2 = Set.indicator {z : ℝ × ℝ | z.2 ≤ z.1} (fun z => f z.1 * g z.2) := by
    funext z; by_cases h : z.2 ≤ z.1 <;> simp [hφ2d, Set.indicator_apply, h]
  have hφ1 : Integrable φ1 (μ.prod μ) := by rw [e1]; exact hfg.indicator hm1
  have hφ2 : Integrable φ2 (μ.prod μ) := by rw [e2]; exact hfg2.indicator hm1
  have hφ2s : Integrable (fun z => φ2 z.swap) (μ.prod μ) := hφ2.swap
  have hsec : ∀ᵐ s ∂μ, ((∫ r in Set.Icc 0 s, f r) * g s + f s * ∫ r in Set.Icc 0 s, g r) =
      ∫ r, (φ1 (s, r) + φ2 (s, r)) ∂μ := by
    filter_upwards [hφ1.prod_right_ae, hφ2.prod_right_ae, ae_restrict_mem measurableSet_Icc]
      with s h1 h2 hs
    rw [integral_add h1 h2, hanti f s hs, hanti g s hs]
    simp only [hφ1d, hφ2d, integral_mul_const, integral_const_mul]
  have hD : ∀ᵐ z ∂(μ.prod μ), z.2 ≠ z.1 := by
    have hs : MeasurableSet {z : ℝ × ℝ | z.2 ≠ z.1} :=
      (measurableSet_eq_fun measurable_snd measurable_fst).compl
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hs).2 (Eventually.of_forall fun x => ?_)
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  rw [integral_congr_ae hsec, ← integral_prod (fun z => φ1 z + φ2 z) (hφ1.add hφ2),
    integral_add hφ1 hφ2, ← integral_prod_swap φ2, ← integral_add hφ1 hφ2s]
  have hdiag : ∫ z, (φ1 z + φ2 z.swap) ∂(μ.prod μ) = ∫ z, g z.1 * f z.2 ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hD] with z hz
    simp only [hφ1d, hφ2d, Prod.fst_swap, Prod.snd_swap, Set.indicator_apply, Set.mem_Iic]
    rcases lt_or_gt_of_ne hz with h | h
    · simp [h.le, not_le.2 h, mul_comm]
    · simp [h.le, not_le.2 h, mul_comm]
  rw [hdiag, integral_prod_mul (fun r => g r) (fun r => f r)]
  exact mul_comm _ _

theorem iadd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ := integral_add hf hg

theorem integral_add7 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f1 f2 f3 f4 f5 f6 f7 : α → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) (h5 : Integrable f5 μ) (h6 : Integrable f6 μ)
    (h7 : Integrable f7 μ) :
    ∫ x, (f1 x + f2 x + f3 x + f4 x + f5 x + f6 x + f7 x) ∂μ =
      ∫ x, f1 x ∂μ + ∫ x, f2 x ∂μ + ∫ x, f3 x ∂μ + ∫ x, f4 x ∂μ + ∫ x, f5 x ∂μ +
        ∫ x, f6 x ∂μ + ∫ x, f7 x ∂μ := by
  have i2 : Integrable (fun x => f1 x + f2 x) μ := h1.add h2
  have i3 : Integrable (fun x => f1 x + f2 x + f3 x) μ := i2.add h3
  have i4 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x) μ := i3.add h4
  have i5 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x + f5 x) μ := i4.add h5
  have i6 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x + f5 x + f6 x) μ := i5.add h6
  rw [iadd i6 h7, iadd i5 h6, iadd i4 h5, iadd i3 h4, iadd i2 h3, iadd h1 h2]

theorem integral_add9 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f1 f2 f3 f4 f5 f6 f7 f8 f9 : α → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) (h5 : Integrable f5 μ) (h6 : Integrable f6 μ)
    (h7 : Integrable f7 μ) (h8 : Integrable f8 μ) (h9 : Integrable f9 μ) :
    ∫ x, (f1 x + f2 x + f3 x + f4 x + f5 x + f6 x + f7 x + f8 x + f9 x) ∂μ =
      ∫ x, f1 x ∂μ + ∫ x, f2 x ∂μ + ∫ x, f3 x ∂μ + ∫ x, f4 x ∂μ + ∫ x, f5 x ∂μ +
        ∫ x, f6 x ∂μ + ∫ x, f7 x ∂μ + ∫ x, f8 x ∂μ + ∫ x, f9 x ∂μ := by
  have i2 : Integrable (fun x => f1 x + f2 x) μ := h1.add h2
  have i3 : Integrable (fun x => f1 x + f2 x + f3 x) μ := i2.add h3
  have i4 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x) μ := i3.add h4
  have i5 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x + f5 x) μ := i4.add h5
  have i6 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x + f5 x + f6 x) μ := i5.add h6
  have i7 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x + f5 x + f6 x + f7 x) μ := i6.add h7
  have i8 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x + f5 x + f6 x + f7 x + f8 x) μ :=
    i7.add h8
  rw [iadd i8 h9, iadd i7 h8, iadd i6 h7, iadd i5 h6, iadd i4 h5, iadd i3 h4, iadd i2 h3,
    iadd h1 h2]

theorem integral_three_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u1 u2 u3 v1 v2 v3 : α → ℝ} (hu1 : MemLp u1 2 μ) (hu2 : MemLp u2 2 μ) (hu3 : MemLp u3 2 μ)
    (hv1 : MemLp v1 2 μ) (hv2 : MemLp v2 2 μ) (hv3 : MemLp v3 2 μ) :
    ∫ x, (u1 x + u2 x + u3 x) * (v1 x + v2 x + v3 x) ∂μ =
      ∫ x, u1 x * v1 x ∂μ + ∫ x, u1 x * v2 x ∂μ + ∫ x, u1 x * v3 x ∂μ +
      ∫ x, u2 x * v1 x ∂μ + ∫ x, u2 x * v2 x ∂μ + ∫ x, u2 x * v3 x ∂μ +
      ∫ x, u3 x * v1 x ∂μ + ∫ x, u3 x * v2 x ∂μ + ∫ x, u3 x * v3 x ∂μ := by
  have e : (fun x => (u1 x + u2 x + u3 x) * (v1 x + v2 x + v3 x)) = fun x =>
      u1 x * v1 x + u1 x * v2 x + u1 x * v3 x + u2 x * v1 x + u2 x * v2 x + u2 x * v3 x +
      u3 x * v1 x + u3 x * v2 x + u3 x * v3 x := by funext x; ring
  rw [e]
  exact integral_add9 (hu1.integrable_mul hv1) (hu1.integrable_mul hv2) (hu1.integrable_mul hv3)
    (hu2.integrable_mul hv1) (hu2.integrable_mul hv2) (hu2.integrable_mul hv3)
    (hu3.integrable_mul hv1) (hu3.integrable_mul hv2) (hu3.integrable_mul hv3)

theorem integral_rhs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {x1 x2 x3 y1 y2 y3 a b G : α → ℝ} (hx1 : MemLp x1 2 μ) (hx2 : MemLp x2 2 μ)
    (hx3 : MemLp x3 2 μ) (hy1 : MemLp y1 2 μ) (hy2 : MemLp y2 2 μ) (hy3 : MemLp y3 2 μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hG : Integrable G μ) :
    ∫ q, ((x1 q + x2 q + x3 q) * b q + a q * (y1 q + y2 q + y3 q) + G q) ∂μ =
      ∫ q, x1 q * b q ∂μ + ∫ q, x2 q * b q ∂μ + ∫ q, x3 q * b q ∂μ + ∫ q, a q * y1 q ∂μ +
      ∫ q, a q * y2 q ∂μ + ∫ q, a q * y3 q ∂μ + ∫ q, G q ∂μ := by
  have e : (fun q => (x1 q + x2 q + x3 q) * b q + a q * (y1 q + y2 q + y3 q) + G q) = fun q =>
      x1 q * b q + x2 q * b q + x3 q * b q + a q * y1 q + a q * y2 q + a q * y3 q + G q := by
    funext q; ring
  rw [e]
  exact integral_add7 (hx1.integrable_mul hb) (hx2.integrable_mul hb) (hx3.integrable_mul hb)
    (ha.integrable_mul hy1) (ha.integrable_mul hy2) (ha.integrable_mul hy3) hG

end Peng1990.SMP.Semimart

namespace Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0}
  {X Y : ℝ≥0 → Ω → ℝ} {X0 Y0 : Ω → ℝ} {a b : ℝ≥0 → Ω → ℝ} {γ δ : Fin d → ℝ≥0 → Ω → ℝ}

open Semimart

private theorem semimart_itoAdd (hB : IsStdBrownian P B) {T : ℝ≥0} {j : Fin d}
    {H H' J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J') :
    IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (fun s ω => H s ω + H' s ω)
      (fun t ω => J t ω + J' t ω) := ito_add_B hB hJ hJ'

theorem Semimart.moment_bound (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ) (k : ℕ) (hk : 1 ≤ k)
    (h0 : MemLp X0 ((2 * k : ℕ) : ℝ≥0∞) P) (ha : LmF (brownianFiltration hB) P T (2 * k) a)
    (hγ : ∀ j, LmF (brownianFiltration hB) P T (2 * k) (γ j)) :
    MomBdd P T (2 * k) X := by
  obtain ⟨hXp, -, -, -, J, hJ, hXeq⟩ := hX
  have hm : 1 ≤ 2 * k := by omega
  have hm' : (1 : ℝ≥0∞) ≤ ((2 * k : ℕ) : ℝ≥0∞) := by exact_mod_cast hm
  set Ca : ℝ≥0∞ := (ENNReal.ofReal T ^ (2 * k - 1) *
    ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ‖a r.toNNReal ω‖ₑ ^ (2 * k) ∂volume ∂P) ^ (1 / ((2 * k : ℕ) : ℝ))
  have hCa : Ca < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ha.2).ne
  have hdI : ∀ t ≤ T, eLpNorm (dI a t) ((2 * k : ℕ) : ℝ≥0∞) P ≤ Ca := fun t ht =>
    eLpNorm_le_of_lintegral_le (2 * k) hm (lintegral_dI_pow_le_T ha.1 ht (2 * k) hm)
  choose CJ hCJ hJbd using fun j => ito_eLpNorm_bound hB (hJ j) k hk (hγ j)
  have key : ∀ t ≤ T, eLpNorm (X t) ((2 * k : ℕ) : ℝ≥0∞) P ≤
      eLpNorm X0 ((2 * k : ℕ) : ℝ≥0∞) P + Ca + ∑ j, CJ j := by
    intro t ht
    have hJm : ∀ j, AEStronglyMeasurable (J j t) P :=
      fun j => (ito_memLp hB (hJ j) ht).aestronglyMeasurable
    have hae : X t =ᵐ[P] X0 + dI a t + ∑ j, J j t := by
      filter_upwards [hXeq t ht] with ω hω
      simp [hω, Finset.sum_apply, dI]
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add_le ((h0.aestronglyMeasurable).add
      (dI_memLp hm ha ht).aestronglyMeasurable) (Finset.aestronglyMeasurable_sum _
        fun j _ => hJm j) hm').trans ?_
    gcongr
    · refine (eLpNorm_add_le h0.aestronglyMeasurable (dI_memLp hm ha ht).aestronglyMeasurable
        hm').trans ?_
      gcongr
      exact hdI t ht
    · refine (eLpNorm_sum_le (fun j _ => hJm j) hm').trans ?_
      exact Finset.sum_le_sum fun j _ => hJbd j t ht
  unfold MomBdd
  refine lt_of_le_of_lt (iSup₂_le fun t ht => lintegral_le_of_eLpNorm_le (2 * k) hm (key t ht)) ?_
  refine ENNReal.pow_lt_top ?_
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h0.2, hCa⟩, ?_⟩
  exact ENNReal.sum_lt_top.2 fun j _ => hCJ j

theorem Semimart.momBdd2_aux (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ) : MomBdd P T 2 X := by
  have := Semimart.moment_bound hB hX 1 le_rfl (by simpa using hX.2.1) hX.2.2.1 hX.2.2.2.1
  exact this

theorem semimart_of_itoProcess (hB : IsStdBrownian P B) {ι : Type*} [Fintype ι] {ξ : ι → ℝ}
    {a : ℝ≥0 → Ω → ι → ℝ} {γ : Fin d → ℝ≥0 → Ω → ι → ℝ} {x : ℝ≥0 → Ω → ι → ℝ}
    (hx : IsItoProcess (brownianFiltration hB) P T B ξ a γ x)
    (ha : ∀ i, L2F (brownianFiltration hB) P T (fun s ω => a s ω i)) (i : ι) :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => x t ω i) (fun _ => ξ i)
      (fun s ω => a s ω i) (fun j s ω => γ j s ω i) := by
  obtain ⟨hxp, -, J, hJ, hxeq⟩ := hx
  refine ⟨fun t => (continuous_apply i).comp_stronglyMeasurable (hxp t), memLp_const _, ha i,
    fun j => (hJ i j).1, fun j => J i j, fun j => hJ i j, fun t ht => ?_⟩
  filter_upwards [hxeq t ht] with ω ⟨hint, hω⟩
  rw [hω i, eval_integral (fun i' => (Integrable.eval hint) i')]

theorem semimart_of_bsde (hB : IsStdBrownian P B) {ι : Type*} [Fintype ι] {ξ : Ω → ι → ℝ}
    {F : ℝ≥0 → Ω → (ι → ℝ) → (Fin d → ι → ℝ) → (ι → ℝ)}
    {p : ℝ≥0 → Ω → ι → ℝ} {K : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (h : SolvesBSDE (brownianFiltration hB) P T B ξ F p K)
    (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (hF : ∀ i, L2F (brownianFiltration hB) P T (fun s ω => F s ω (p s ω) (fun j => K j s ω) i))
    (i : ι) :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => p t ω i) (fun ω => p 0 ω i)
      (fun s ω => - F s ω (p s ω) (fun j => K j s ω) i) (fun j s ω => K j s ω i) := by
  obtain ⟨hp, hK, J, hJ, heq⟩ := h
  set Fi : ℝ≥0 → Ω → ℝ := fun s ω => F s ω (p s ω) (fun j => K j s ω) i with hFi_def
  have h0 := heq 0 (by simp)
  have hJ0 : ∀ j, J i j 0 =ᵐ[P] 0 := fun j => ito_zero_at_zero (hJ i j)

  have hp0 : (fun ω => p 0 ω i) =ᵐ[P]
      fun ω => ξ ω i + dI Fi T ω - ∑ j, (J i j T ω - J i j 0 ω) := by
    filter_upwards [h0] with ω ⟨hint, hω⟩
    rw [hω i, eval_integral (fun i' => (Integrable.eval hint) i')]
    simp [dI, Fi]
  have hmem0 : MemLp (fun ω => p 0 ω i) 2 P := by
    refine MemLp.ae_eq hp0.symm ?_
    refine ((hξ i).add (by simpa using dI_memLp (m := 2) (by norm_num) (hF i) le_rfl)).sub ?_
    refine memLp_finsetSum _ fun j _ => ?_
    exact (ito_memLp hB (hJ i j) le_rfl).sub (ito_memLp hB (hJ i j) (by simp))
  refine ⟨fun t => (continuous_apply i).comp_stronglyMeasurable (hp.1 t), hmem0, L2F_neg (hF i),
    fun j => (hJ i j).1, fun j => J i j, fun j => hJ i j, fun t ht => ?_⟩
  have hFint := L2F_ae_integrableOn (hF i) (le_refl (T : ℝ))
  filter_upwards [heq t ht, h0, hFint, ae_all_iff.2 hJ0] with ω ⟨hint, hω⟩ ⟨hint0, hω0⟩ hFω hJ0ω
  rw [hω i, hω0 i, eval_integral (fun i' => (Integrable.eval hint) i'),
    eval_integral (fun i' => (Integrable.eval hint0) i')]
  have hsplit : ∫ s in Set.Icc (0 : ℝ) T, Fi s.toNNReal ω =
      (∫ s in Set.Icc (0 : ℝ) t, Fi s.toNNReal ω) + ∫ s in Set.Icc (t : ℝ) T, Fi s.toNNReal ω := by
    have ht0 : (0 : ℝ) ≤ t := t.2
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (ht0.trans htT), ← intervalIntegral.integral_of_le ht0,
      ← intervalIntegral.integral_of_le htT]
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · refine (hFω.mono_set ?_).intervalIntegrable
      rw [Set.uIcc_of_le ht0]; exact Set.Icc_subset_Icc le_rfl htT
    · refine (hFω.mono_set ?_).intervalIntegrable
      rw [Set.uIcc_of_le htT]; exact Set.Icc_subset_Icc ht0 le_rfl
  simp only [Fi] at hsplit
  simp only [Pi.zero_apply] at hJ0ω
  simp only [NNReal.coe_zero, hsplit, integral_neg, hJ0ω, sub_zero, Finset.sum_sub_distrib]
  ring

theorem semimart_add (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ)
    (hY : IsSemimart (brownianFiltration hB) P T B Y Y0 b δ) (c : ℝ) :
    IsSemimart (brownianFiltration hB) P T B (fun t ω => X t ω + c * Y t ω)
      (fun ω => X0 ω + c * Y0 ω) (fun s ω => a s ω + c * b s ω)
      (fun j s ω => γ j s ω + c * δ j s ω) := by
  obtain ⟨hXp, hX0, ha, hγ, J, hJ, hXeq⟩ := hX
  obtain ⟨hYp, hY0, hb, hδ, K, hK, hYeq⟩ := hY
  refine ⟨fun i => (hXp i).add ((hYp i).const_mul c), hX0.add (hY0.const_mul c),
    L2F_lincomb ha hb c, fun j => L2F_lincomb (hγ j) (hδ j) c,
    fun j t ω => J j t ω + c * K j t ω, fun j => semimart_itoAdd hB (hJ j) (ito_smul (hK j) c),
    fun t ht => ?_⟩
  have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
  filter_upwards [hXeq t ht, hYeq t ht, L2F_ae_integrableOn ha htT, L2F_ae_integrableOn hb htT]
    with ω h1 h2 h3 h4
  rw [h1, h2, integral_add h3 (h4.const_mul c), integral_const_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem semimart_congr (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ) {X' : ℝ≥0 → Ω → ℝ}
    (hX' : IsStronglyProgressive (brownianFiltration hB) X') (h : ∀ t ≤ T, X t =ᵐ[P] X' t) :
    IsSemimart (brownianFiltration hB) P T B X' X0 a γ := by
  obtain ⟨-, hX0, ha, hγ, J, hJ, hXeq⟩ := hX
  refine ⟨hX', hX0, ha, hγ, J, hJ, fun t ht => ?_⟩
  filter_upwards [h t ht, hXeq t ht] with ω h1 h2
  rw [← h1, h2]

theorem semimart_congr_coeff (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ) {X0' : Ω → ℝ}
    {a' : ℝ≥0 → Ω → ℝ} {γ' : Fin d → ℝ≥0 → Ω → ℝ}
    (h0 : X0 =ᵐ[P] X0')
    (ha' : L2F (brownianFiltration hB) P T a') (hγ' : ∀ j, L2F (brownianFiltration hB) P T (γ' j))
    (ha : ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod P),
      a q.1.toNNReal q.2 = a' q.1.toNNReal q.2)
    (hγ : ∀ j, ∀ᵐ q ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod P),
      γ j q.1.toNNReal q.2 = γ' j q.1.toNNReal q.2) :
    IsSemimart (brownianFiltration hB) P T B X X0' a' γ' := by
  obtain ⟨hXp, hX0, -, -, J, hJ, hXeq⟩ := hX
  refine ⟨hXp, hX0.ae_eq h0, ha', hγ', J, fun j => ito_congr_integrand (hJ j) (hγ' j) (hγ j),
    fun t ht => ?_⟩
  have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
  filter_upwards [hXeq t ht, h0, ae_swap_of_ae_prod ha] with ω h1 h2 h3
  rw [h1, h2]
  congr 2
  refine integral_congr_ae ?_
  exact ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc le_rfl htT) h3

theorem semimart_memLp (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (X t) 2 P := by
  have hb := Semimart.momBdd2_aux hB hX
  have hsm : AEStronglyMeasurable (X t) P :=
    ((hX.1.stronglyAdapted t).mono ((brownianFiltration hB).le t)).aestronglyMeasurable
  have := memLp_nat_of_lintegral hsm 2 (by norm_num)
    (lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P) t ht) hb)
  simpa using this

theorem semimart_momBdd2 (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ) : MomBdd P T 2 X := by
  exact Semimart.momBdd2_aux hB hX

theorem semimart_moment (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ) (k : ℕ) (hk : 1 ≤ k)
    (h0 : MemLp X0 ((2 * k : ℕ) : ℝ≥0∞) P) (ha : LmF (brownianFiltration hB) P T (2 * k) a)
    (hγ : ∀ j, LmF (brownianFiltration hB) P T (2 * k) (γ j)) :
    MomBdd P T (2 * k) X := by
  exact Semimart.moment_bound hB hX k hk h0 ha hγ

theorem semimart_expect_mul_integrable (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ)
    (hY : IsSemimart (brownianFiltration hB) P T B Y Y0 b δ) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun q : ℝ × Ω => X q.1.toNNReal q.2 * b q.1.toNNReal q.2
        + a q.1.toNNReal q.2 * Y q.1.toNNReal q.2
        + ∑ j, γ j q.1.toNNReal q.2 * δ j q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
  have hXm := momBdd_memLp2 hX.1 (semimart_momBdd2 hB hX) ht
  have hYm := momBdd_memLp2 hY.1 (semimart_momBdd2 hB hY) ht
  have hbm := L2F_memLp2 hY.2.2.1 ht
  have ham := L2F_memLp2 hX.2.2.1 ht
  have h1 : Integrable (fun q : ℝ × Ω => X q.1.toNNReal q.2 * b q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := hXm.integrable_mul hbm
  have h2 : Integrable (fun q : ℝ × Ω => a q.1.toNNReal q.2 * Y q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := ham.integrable_mul hYm
  have h3 : Integrable (fun q : ℝ × Ω => ∑ j, γ j q.1.toNNReal q.2 * δ j q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) :=
    integrable_finsetSum _ fun j _ =>
      (L2F_memLp2 (hX.2.2.2.1 j) ht).integrable_mul (L2F_memLp2 (hY.2.2.2.1 j) ht)
  exact (h1.add h2).add h3

theorem semimart_expect_mul (hB : IsStdBrownian P B)
    (hX : IsSemimart (brownianFiltration hB) P T B X X0 a γ)
    (hY : IsSemimart (brownianFiltration hB) P T B Y Y0 b δ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, X t ω * Y t ω ∂P = ∫ ω, X0 ω * Y0 ω ∂P +
      ∫ ω, ∫ s in Set.Icc (0 : ℝ) t,
        (X s.toNNReal ω * b s.toNNReal ω + a s.toNNReal ω * Y s.toNNReal ω
          + ∑ j, γ j s.toNNReal ω * δ j s.toNNReal ω) ∂volume ∂P := by
  have hF := semimart_expect_mul_integrable hB hX hY ht
  have hXmb := semimart_momBdd2 hB hX
  have hYmb := semimart_momBdd2 hB hY
  have hXz := semimart_memLp hB hX (t := 0) (by simp)
  have hYz := semimart_memLp hB hY (t := 0) (by simp)
  obtain ⟨hXp, hX0, ha, hγ, J, hJ, hXe⟩ := hX
  obtain ⟨hYp, hY0, hb, hδ, K, hK, hYe⟩ := hY
  have htT : (t : ℝ) ≤ T := by exact_mod_cast ht

  have hA : MemLp (dI a t) 2 P := by simpa using dI_memLp (m := 2) (by norm_num) ha ht
  have hC : MemLp (dI b t) 2 P := by simpa using dI_memLp (m := 2) (by norm_num) hb ht
  have hMs : ∀ s ≤ T, MemLp (fun ω => ∑ j, J j s ω) 2 P := fun s hs =>
    memLp_finsetSum _ fun j _ => ito_memLp hB (hJ j) hs
  have hNs : ∀ s ≤ T, MemLp (fun ω => ∑ j, K j s ω) 2 P := fun s hs =>
    memLp_finsetSum _ fun j _ => ito_memLp hB (hK j) hs

  have hX' := momBdd_memLp2 hXp hXmb ht
  have hY' := momBdd_memLp2 hYp hYmb ht
  have ha' := L2F_memLp2 ha ht
  have hb' := L2F_memLp2 hb ht
  have hγ' := fun j => L2F_memLp2 (hγ j) ht
  have hδ' := fun j => L2F_memLp2 (hδ j) ht
  have hX0' : MemLp (fun q : ℝ × Ω => X0 q.2) 2 ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) :=
    hX0.comp_snd _
  have hY0' : MemLp (fun q : ℝ × Ω => Y0 q.2) 2 ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) :=
    hY0.comp_snd _
  have hA' := dI_memLp_prod (Q := P) ha ht
  have hC' := dI_memLp_prod (Q := P) hb ht
  obtain ⟨Mt, hMt⟩ : ∃ f : ℝ × Ω → ℝ,
      f = fun q => X q.1.toNNReal q.2 - X0 q.2 - dI a q.1 q.2 := ⟨_, rfl⟩
  obtain ⟨Nt, hNt⟩ : ∃ f : ℝ × Ω → ℝ,
      f = fun q => Y q.1.toNNReal q.2 - Y0 q.2 - dI b q.1 q.2 := ⟨_, rfl⟩
  have hMt' : MemLp Mt 2 ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
    rw [hMt]; exact (hX'.sub hX0').sub hA'
  have hNt' : MemLp Nt 2 ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
    rw [hNt]; exact (hY'.sub hY0').sub hC'
  have hMtJ : ∀ s : ℝ≥0, s ≤ t → ∀ᵐ ω ∂P, Mt ((s : ℝ), ω) = ∑ j, J j s ω := by
    intro s hs
    filter_upwards [hXe s (hs.trans ht)] with ω hω
    rw [hMt]
    simp only [Real.toNNReal_coe, hω, dI]
    ring
  have hNtK : ∀ s : ℝ≥0, s ≤ t → ∀ᵐ ω ∂P, Nt ((s : ℝ), ω) = ∑ j, K j s ω := by
    intro s hs
    filter_upwards [hYe s (hs.trans ht)] with ω hω
    rw [hNt]
    simp only [Real.toNNReal_coe, hω, dI]
    ring
  have hJ0 : ∀ j, J j 0 =ᵐ[P] 0 := fun j => ito_zero_at_zero (hJ j)
  have hK0 : ∀ j, K j 0 =ᵐ[P] 0 := fun j => ito_zero_at_zero (hK j)
  have hz : ∀ f : ℝ → ℝ, ∫ s in Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ), f s = 0 :=
    fun f => setIntegral_measure_zero f (by simp)
  have hX0e : X0 =ᵐ[P] X 0 := by
    filter_upwards [hXe 0 (by simp), ae_all_iff.2 hJ0] with ω hω hj
    rw [hω, hz]
    simp only [Pi.zero_apply] at hj
    simp [hj]
  have hY0e : Y0 =ᵐ[P] Y 0 := by
    filter_upwards [hYe 0 (by simp), ae_all_iff.2 hK0] with ω hω hj
    rw [hω, hz]
    simp only [Pi.zero_apply] at hj
    simp [hj]

  have e1 : ∫ ω, X0 ω * dI b t ω ∂P =
      ∫ q, X0 q.2 * b q.1.toNNReal q.2 ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
    rw [integral_prod_symm (fun q : ℝ × Ω => X0 q.2 * b q.1.toNNReal q.2)
      (hX0'.integrable_mul hb')]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [dI]
    rw [integral_const_mul]
  have e2 : ∫ ω, dI a t ω * Y0 ω ∂P =
      ∫ q, a q.1.toNNReal q.2 * Y0 q.2 ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
    rw [integral_prod_symm (fun q : ℝ × Ω => a q.1.toNNReal q.2 * Y0 q.2)
      (ha'.integrable_mul hY0')]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [dI]
    rw [integral_mul_const]

  have e3 : ∫ ω, dI a t ω * dI b t ω ∂P =
      ∫ q, dI a q.1 q.2 * b q.1.toNNReal q.2 ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) +
      ∫ q, a q.1.toNNReal q.2 * dI b q.1 q.2 ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
    have i1 : Integrable (fun q : ℝ × Ω => dI a q.1 q.2 * b q.1.toNNReal q.2)
        ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := hA'.integrable_mul hb'
    have i2 : Integrable (fun q : ℝ × Ω => a q.1.toNNReal q.2 * dI b q.1 q.2)
        ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := ha'.integrable_mul hC'
    rw [← integral_add i1 i2, integral_prod_symm (fun q : ℝ × Ω =>
      dI a q.1 q.2 * b q.1.toNNReal q.2 + a q.1.toNNReal q.2 * dI b q.1 q.2) (i1.add i2)]
    refine integral_congr_ae ?_
    filter_upwards [L2F_ae_integrableOn ha htT, L2F_ae_integrableOn hb htT] with ω h1 h2
    simp only [dI]
    exact prod_antideriv h1 h2

  have e4 : ∫ ω, dI a t ω * ∑ j, K j t ω ∂P =
      ∫ q, a q.1.toNNReal q.2 * Nt q ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) :=
    drift_mart (𝓕 := brownianFiltration hB) ha (N := fun s ω => ∑ j, K j s ω) hNs
      (fun s u hsu hu => ito_sum_mart hB hK hsu hu) ht hNt' hNtK
  have e5 : ∫ ω, (∑ j, J j t ω) * dI b t ω ∂P =
      ∫ q, Mt q * b q.1.toNNReal q.2 ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
    have h := drift_mart (𝓕 := brownianFiltration hB) hb (N := fun s ω => ∑ j, J j s ω) hMs
      (fun s u hsu hu => ito_sum_mart hB hJ hsu hu) ht hMt' hMtJ
    calc ∫ ω, (∑ j, J j t ω) * dI b t ω ∂P = ∫ ω, dI b t ω * ∑ j, J j t ω ∂P := by
          congr 1; funext ω; exact mul_comm _ _
      _ = ∫ q, b q.1.toNNReal q.2 * Mt q ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := h
      _ = _ := by congr 1; funext q; exact mul_comm _ _

  have e6 : ∫ ω, (∑ j, J j t ω) * (∑ j, K j t ω) ∂P =
      ∫ q, ∑ j, γ j q.1.toNNReal q.2 * δ j q.1.toNNReal q.2
        ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
    have hsplit : ∫ ω, (∑ j, J j t ω) * (∑ j, K j t ω) ∂P =
        ∑ j, ∑ j', ∫ ω, J j t ω * K j' t ω ∂P := by
      have hi : ∀ j j', Integrable (fun ω => J j t ω * K j' t ω) P := fun j j' =>
        (ito_memLp hB (hJ j) ht).integrable_mul (ito_memLp hB (hK j') ht)
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun j' _ => hi j j'))]
      exact Finset.sum_congr rfl (fun j _ => integral_finsetSum _ (fun j' _ => hi j j'))
    have hi2 : ∀ j, Integrable (fun q : ℝ × Ω => γ j q.1.toNNReal q.2 * δ j q.1.toNNReal q.2)
        ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := fun j =>
      (hγ' j).integrable_mul (hδ' j)
    rw [hsplit, integral_finsetSum _ (fun j _ => hi2 j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single j]
    · rw [ito_isometry hB (hJ j) (hK j) ht, if_pos rfl]
      exact (integral_prod_symm (fun q : ℝ × Ω => γ j q.1.toNNReal q.2 * δ j q.1.toNNReal q.2)
        ((hγ' j).integrable_mul (hδ' j))).symm
    · intro j' _ hj'
      rw [ito_isometry hB (hJ j) (hK j') ht, if_neg (Ne.symm hj')]
    · intro h; exact absurd (Finset.mem_univ j) h

  have e7 : ∫ ω, X0 ω * ∑ j, K j t ω ∂P = 0 := by
    have h1 : ∫ ω, X0 ω * ∑ j, K j t ω ∂P = ∫ ω, X 0 ω * ∑ j, K j t ω ∂P :=
      integral_congr_ae (by filter_upwards [hX0e] with ω hω; rw [hω])
    have h2 := orth (𝓕 := brownianFiltration hB) (s := 0) (hXp.stronglyAdapted 0) hXz
      (hNs t ht) (hNs 0 (by simp)) (ito_sum_mart hB hK (by simp) ht)
    have h3 : ∫ ω, X 0 ω * ∑ j, K j 0 ω ∂P = 0 := by
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
      filter_upwards [ae_all_iff.2 hK0] with ω hω
      simp only [Pi.zero_apply] at hω
      simp [hω]
    rw [h1, h2, h3]
  have e8 : ∫ ω, (∑ j, J j t ω) * Y0 ω ∂P = 0 := by
    have h1 : ∫ ω, (∑ j, J j t ω) * Y0 ω ∂P = ∫ ω, Y 0 ω * ∑ j, J j t ω ∂P :=
      integral_congr_ae (by
        filter_upwards [hY0e] with ω hω
        rw [hω]; exact mul_comm _ _)
    have h2 := orth (𝓕 := brownianFiltration hB) (s := 0) (hYp.stronglyAdapted 0) hYz
      (hMs t ht) (hMs 0 (by simp)) (ito_sum_mart hB hJ (by simp) ht)
    have h3 : ∫ ω, Y 0 ω * ∑ j, J j 0 ω ∂P = 0 := by
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
      filter_upwards [ae_all_iff.2 hJ0] with ω hω
      simp only [Pi.zero_apply] at hω
      simp [hω]
    rw [h1, h2, h3]

  have hL : ∫ ω, X t ω * Y t ω ∂P = ∫ ω, (X0 ω + dI a t ω + ∑ j, J j t ω) *
      (Y0 ω + dI b t ω + ∑ j, K j t ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hXe t ht, hYe t ht] with ω h1 h2
    simp only [h1, h2, dI]
  rw [hL, integral_three_mul (u3 := fun ω => ∑ j, J j t ω) (v3 := fun ω => ∑ j, K j t ω)
    hX0 hA (hMs t ht) hY0 hC (hNs t ht)]

  have hR : ∫ ω, ∫ s in Set.Icc (0 : ℝ) t,
        (X s.toNNReal ω * b s.toNNReal ω + a s.toNNReal ω * Y s.toNNReal ω
          + ∑ j, γ j s.toNNReal ω * δ j s.toNNReal ω) ∂volume ∂P =
      ∫ q, ((X0 q.2 + dI a q.1 q.2 + Mt q) * b q.1.toNNReal q.2 +
        a q.1.toNNReal q.2 * (Y0 q.2 + dI b q.1 q.2 + Nt q) +
        ∑ j, γ j q.1.toNNReal q.2 * δ j q.1.toNNReal q.2)
          ∂((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by
    refine Eq.trans (integral_prod_symm (fun q : ℝ × Ω => X q.1.toNNReal q.2 * b q.1.toNNReal q.2
        + a q.1.toNNReal q.2 * Y q.1.toNNReal q.2
        + ∑ j, γ j q.1.toNNReal q.2 * δ j q.1.toNNReal q.2) hF).symm ?_
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hMt, hNt]
    ring
  rw [hR, integral_rhs hX0' hA' hMt' hY0' hC' hNt' ha' hb'
    (G := fun q => ∑ j, γ j q.1.toNNReal q.2 * δ j q.1.toNNReal q.2)
    (integrable_finsetSum _ fun j _ => (hγ' j).integrable_mul (hδ' j))]
  linarith [e1, e2, e3, e4, e5, e6, e7, e8]

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ}
  {γ : Fin d → ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (hX : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B X X0 a γ) {X0' : Ω → ℝ} {a' : ℝ≥0 → Ω → ℝ}
  {γ' : Fin d → ℝ≥0 → Ω → ℝ} (h0 : X0 =ᵐ[P] X0') (ha' : Peng1990.SMP.L2F (Peng1990.SMP.brownianFiltration hB) P T a')
  (hγ' : ∀ (j : Fin d), Peng1990.SMP.L2F (Peng1990.SMP.brownianFiltration hB) P T (γ' j))
  (ha : ∀ᵐ (q : ℝ × Ω) ∂((volume : Measure ℝ).restrict (Set.Icc 0 ↑T)).prod P, a q.1.toNNReal q.2 = a' q.1.toNNReal q.2)
  (hγ :
    ∀ (j : Fin d), ∀ᵐ (q : ℝ × Ω) ∂((volume : Measure ℝ).restrict (Set.Icc 0 ↑T)).prod P, γ j q.1.toNNReal q.2 = γ' j q.1.toNNReal q.2) :
    IsSemimart (brownianFiltration hB) P T B X X0' a' γ' := by
  apply Peng1990.SMP.semimart_congr_coeff <;> assumption

