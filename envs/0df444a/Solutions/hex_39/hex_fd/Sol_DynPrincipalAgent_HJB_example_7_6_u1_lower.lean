-- Prove2me | solution 1 for DynPrincipalAgent.HJB.example_7_6_u1_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:07:23.995644+00:00
-- url     : https://prove2.me/submissions/ee057795-eb0a-45fe-a438-957250f8f83b

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_94.hex_be.Thm_Peng1990_SMP_ito_unique_ae
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_7d.hex_9d.Thm_Peng1990_SMP_ito_add
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_d9.hex_b6.Thm_Peng1990_SMP_ito_isometry
import Theorems.hex_83.hex_c2.Thm_Peng1990_SMP_ito_memLp
import Theorems.hex_35.hex_d7.Thm_DynPrincipalAgent_HJB_lemma_2_5
import Theorems.hex_33.hex_ca.Thm_DynPrincipalAgent_HJB_girsanov_bmo_mean_zero
import Theorems.hex_17.hex_b8.Thm_DynPrincipalAgent_HJB_ito_exists_filt
import Theorems.hex_20.hex_15.Thm_DynPrincipalAgent_HJB_lemma_3_4
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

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
namespace Cut

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Cumulative energy `q(s) = ∫₀ˢ |G|²`. -/
noncomputable def qq (G : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x in Icc (0:ℝ) s, ‖G x.toNNReal ω‖ₑ ^ 2

lemma qq_mono (G : ℝ≥0 → Ω → ℝ) (ω : Ω) : Monotone (fun s => qq G s ω) := fun _ _ h =>
  lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast h))

/-- The cumulative energy of a progressive process is progressive. -/
lemma qq_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (i : ℝ≥0) :
    Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)] (fun p : Iic i × Ω => qq G p.1 p.2) := by
  let _ : MeasurableSpace Ω := 𝓕 i
  have he : Measurable (fun q : (Iic i × Ω) × ℝ =>
      ((⟨min q.2.toNNReal i, mem_Iic.2 (min_le_right _ _)⟩ : Iic i), q.1.2)) :=
    ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk.prodMk
      (measurable_snd.comp measurable_fst)
  have hg : Measurable (fun q : (Iic i × Ω) × ℝ => ‖G (min q.2.toNNReal i) q.1.2‖ₑ ^ 2) :=
    (((hG i).comp_measurable he).measurable.enorm).pow_const 2
  set S : Set ((Iic i × Ω) × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ ((q.1.1 : ℝ≥0) : ℝ)} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).coe_nnreal_real))
  have hf := (hg.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have heq : (fun p : Iic i × Ω => qq G p.1 p.2) = fun p => ∫⁻ y : ℝ,
      S.indicator (fun q => ‖G (min q.2.toNNReal i) q.1.2‖ₑ ^ 2) (p, y) := by
    funext p
    rw [qq, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Icc (0:ℝ) ((p.1 : ℝ≥0) : ℝ)
    · rw [indicator_of_mem hx, indicator_of_mem (show (p, x) ∈ S from hx)]
      have : x.toNNReal ≤ i :=
        Real.toNNReal_le_iff_le_coe.2 (le_trans hx.2 (by exact_mod_cast p.1.2))
      simp only [min_eq_left this]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show (p, x) ∉ S from hx)]
  rw [heq]; exact hf

/-- The quadratic-variation cut `G · 1{q ≤ n}`. -/
noncomputable def cutQ (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun s ω => if qq G s ω ≤ n then G s ω else 0

lemma cutQ_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (n : ℝ≥0∞) : IsStronglyProgressive 𝓕 (cutQ n G) := by
  intro i
  have hs : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
      {p : Iic i × Ω | qq G p.1 p.2 ≤ n} := measurableSet_le (qq_prog hG i) measurable_const
  exact StronglyMeasurable.ite hs (hG i) stronglyMeasurable_const

lemma cutQ_abs (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : |cutQ n G s ω| ≤ |G s ω| := by
  simp only [cutQ]; split_ifs <;> simp

lemma cutQ_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) (n : ℝ≥0∞) : L2F 𝓕 P T (cutQ n G) := by
  refine ⟨cutQ_prog hG.1 n, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_) hG.2⟩
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (cutQ_abs n G _ ω)) 2

/-- The quadratic variation of the cut process is at most `n`. -/
lemma cutQ_qv (n : ℝ≥0∞) (G : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    ∫⁻ x in Icc (0:ℝ) T, ‖cutQ n G x.toNNReal ω‖ₑ ^ 2 ≤ n := by
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  set D : Set ℝ := {x | qq G x.toNNReal ω ≤ n} with hD
  have hDm : MeasurableSet D :=
    measurableSet_le (show Monotone (fun x : ℝ => qq G x.toNNReal ω) from
      fun _ _ h => qq_mono G ω (Real.toNNReal_le_toNNReal h)).measurable measurable_const
  have h1 : ∫⁻ x in Icc (0:ℝ) T, ‖cutQ n G x.toNNReal ω‖ₑ ^ 2 = ∫⁻ x in Icc (0:ℝ) T ∩ D, f x := by
    rw [inter_comm, ← setLIntegral_indicator hDm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]; simp only [cutQ, show qq G x.toNNReal ω ≤ n from hx, if_true, hf]
    · rw [indicator_of_notMem hx]
      simp only [cutQ, show ¬ qq G x.toNNReal ω ≤ n from hx, if_false]; simp
  rw [h1]
  set S := Icc (0:ℝ) T ∩ D with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe]; simp
  have hbdd : BddAbove S := ⟨T, fun x hx => hx.1.2⟩
  obtain ⟨u, hu, hut, huS⟩ := exists_seq_tendsto_sSup hSne hbdd
  set d := sSup S
  have hsub : S ⊆ (⋃ k, Icc (0:ℝ) (u k)) ∪ {d} := by
    intro x hx
    rcases eq_or_lt_of_le (le_csSup hbdd hx) with h | h
    · exact Or.inr h
    · obtain ⟨k, hk⟩ := (hut.eventually (lt_mem_nhds h)).exists
      exact Or.inl (mem_iUnion.2 ⟨k, hx.1.1, le_of_lt hk⟩)
  calc ∫⁻ x in S, f x ≤ ∫⁻ x in (⋃ k, Icc (0:ℝ) (u k)) ∪ {d}, f x := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x) + ∫⁻ x in ({d} : Set ℝ), f x := lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x := by
        rw [setLIntegral_measure_zero ({d} : Set ℝ) f (by simp), add_zero]
    _ = ⨆ k, ∫⁻ x in Icc (0:ℝ) (u k), f x := by
        rw [← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Icc),
          Monotone.measure_iUnion (fun k k' h => Icc_subset_Icc le_rfl (hu h))]
        exact iSup_congr fun k => withDensity_apply _ measurableSet_Icc
    _ ≤ n := by
        refine iSup_le fun k => ?_
        have hk := (huS k).2
        have h0 : 0 ≤ u k := (huS k).1.1
        simp only [hD, mem_setOf_eq, qq, Real.coe_toNNReal _ h0] at hk
        exact hk

end Cut
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Conv

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma ofReal_int_le {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi]; simp

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)

lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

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
      simp only [min_toNNReal hr.2]
  rw [heq]; exact hi

/-- The path `r ↦ G_r(ω)²` is integrable on `[a, T]` when the energy on `[0, T]` is finite. -/
lemma integrableOn_sq {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) (ω : Ω)
    (hfin : ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤) :
    IntegrableOn (fun r : ℝ => (G r.toNNReal ω) ^ 2) (Icc a T) := by
  have h0 : Measurable (fun r : ℝ => (G (min r.toNNReal T) ω) ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => G (min r.toNNReal T) ω)
      (prog_joint hG T).measurable).pow_const 2
  refine ⟨h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun r hr => ?_)), ?_⟩
  · simp only [min_toNNReal hr.2]
  · have h1 : ∫⁻ r in Icc a T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc ha le_rfl)) hfin
    simpa [HasFiniteIntegral, enorm_pow] using h1

lemma energy_ae_fin {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) : ∀ᵐ ω ∂P, ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ := by
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hG.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  exact ae_lt_top' hGm.aemeasurable hG.2.ne

/-- Itô isometry for the difference of two Itô integrals, bounded on `[0, u]`. -/
lemma ito_iso_diff_u (S : Setting Ω) {t T : ℝ≥0} {H₁ H₂ J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoIntegral (S.filt t) S.P T S.B H₁ J₁) (h₂ : IsItoIntegral (S.filt t) S.P T S.B H₂ J₂)
    {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖J₁ u ω - J₂ u ω‖ₑ ^ 2 ∂S.P ≤
      ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) u, ‖H₁ r.toNNReal ω - H₂ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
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
  refine le_of_eq (lintegral_congr fun r => ?_)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq]
  ring_nf

/-- An Itô integral whose integrand vanishes before `t` vanishes at time `t`. -/
lemma ito_eq_zero_at (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (S.filt t) S.P T S.B H J) (h0 : ∀ s : ℝ≥0, s < t → ∀ ω, H s ω = 0) :
    J t =ᵐ[S.P] fun _ => 0 := by
  have hle := ito_iso_diff_u S hJ (ito_zero (W := S.B)) htT
  have hz : ∀ ω, ∫⁻ r in Icc (0:ℝ) t, ‖H r.toNNReal ω - (fun _ _ => (0:ℝ)) r.toNNReal ω‖ₑ ^ 2
      = 0 := by
    intro ω
    rw [← setLIntegral_congr (Ico_ae_eq_Icc (a := (0:ℝ)) (b := (t:ℝ)))]
    rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => (0:ℝ≥0∞)) fun r hr => ?_]
    · simp
    have : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2
    simp [h0 _ this ω]
  simp only [hz, lintegral_zero, nonpos_iff_eq_zero] at hle
  have hJm : Measurable (J t) := ((hJ.2.1 t).mono ((S.filt t).le t)).measurable
  have := (lintegral_eq_zero_iff ((hJm.sub measurable_const).enorm.pow_const 2)).1 hle
  filter_upwards [this] with ω hω
  simpa using hω

/-- `L²` convergence of Itô integrals from dominated almost-everywhere convergence of the
integrands (dominated convergence + Itô isometry). -/
lemma ito_L2_conv (S : Setting Ω) {t T : ℝ≥0} {H : ℕ → ℝ≥0 → Ω → ℝ} {H₀ G : ℝ≥0 → Ω → ℝ}
    {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    (hJ : ∀ N, IsItoIntegral (S.filt t) S.P T S.B (H N) (J N))
    (hJ₀ : IsItoIntegral (S.filt t) S.P T S.B H₀ J₀)
    (hG : L2F (S.filt t) S.P T G)
    (hbd : ∀ N s ω, |H N s ω - H₀ s ω| ≤ |G s ω|)
    (hconv : ∀ ω, ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2 < ⊤ →
      ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) T)),
        Tendsto (fun N => H N r.toNNReal ω) atTop (𝓝 (H₀ r.toNNReal ω))) :
    Tendsto (fun N => ∫⁻ ω, ‖J N T ω - J₀ T ω‖ₑ ^ 2 ∂S.P) atTop (𝓝 0) := by
  have := S.isProb
  set P := S.P
  set e : ℕ → ℝ≥0∞ := fun N => ∫⁻ ω, ∫⁻ r in Icc (0:ℝ) T,
    ‖H N r.toNNReal ω - H₀ r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P with he
  have hle : ∀ N, ∫⁻ ω, ‖J N T ω - J₀ T ω‖ₑ ^ 2 ∂P ≤ e N := fun N =>
    ito_iso_diff_u S (hJ N) hJ₀ le_rfl
  have hpt : ∀ N ω r, ‖H N r ω - H₀ r ω‖ₑ ^ 2 ≤ ‖G r ω‖ₑ ^ 2 := by
    intro N ω r
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (hbd N r ω)) 2
  have hGm : Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T, ‖G r.toNNReal ω‖ₑ ^ 2) := by
    have hj : Measurable (fun p : ℝ × Ω => ‖G (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
      (prog_joint hG.1 T).measurable.enorm.pow_const 2
    have := hj.lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  have hjN : ∀ N, Measurable (fun p : ℝ × Ω =>
      ‖H N (min p.1.toNNReal T) p.2 - H₀ (min p.1.toNNReal T) p.2‖ₑ ^ 2) := fun N =>
    ((prog_joint (hJ N).1.1 T).measurable.sub
      (prog_joint hJ₀.1.1 T).measurable).enorm.pow_const 2
  have hmeasN : ∀ N, Measurable (fun ω => ∫⁻ r in Icc (0:ℝ) T,
      ‖H N r.toNNReal ω - H₀ r.toNNReal ω‖ₑ ^ 2) := by
    intro N
    have := (hjN N).lintegral_prod_left' (μ := volume.restrict (Icc (0:ℝ) T))
    convert this using 1
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [min_toNNReal hr.2]
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence _ hmeasN
      (fun N => Eventually.of_forall fun ω => lintegral_mono fun r => hpt N ω _) hG.2.ne ?_
    filter_upwards [ae_lt_top' hGm.aemeasurable hG.2.ne] with ω hω
    have h0' : (0 : ℝ≥0∞) = ∫⁻ r in Icc (0:ℝ) T, (0 : ℝ≥0∞) := by simp
    rw [h0']
    refine tendsto_lintegral_of_dominated_convergence' (fun r => ‖G r.toNNReal ω‖ₑ ^ 2) ?_
      (fun N => Eventually.of_forall fun r => hpt N ω _) hω.ne ?_
    · intro N
      have hm := Measurable.of_uncurry_right (f := fun (r : ℝ) (w : Ω) =>
        ‖H N (min r.toNNReal T) w - H₀ (min r.toNNReal T) w‖ₑ ^ 2) (hjN N) (y := ω)
      refine hm.aemeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun r hr => ?_))
      simp only [min_toNNReal hr.2]
    · filter_upwards [hconv ω hω] with r hr
      have h1 : Tendsto (fun N => H N r.toNNReal ω - H₀ r.toNNReal ω) atTop (𝓝 0) := by
        simpa using hr.sub_const (H₀ r.toNNReal ω)
      have h2 := (ENNReal.continuous_pow 2).tendsto _ |>.comp (continuous_enorm.tendsto _ |>.comp h1)
      simpa [Function.comp_def] using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 (fun _ => bot_le) hle

/-- `L²` convergence gives almost-everywhere convergence along a subsequence. -/
lemma subseq_of_L2 {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ N, AEMeasurable (f N) P) (hg : AEMeasurable g P)
    (h : Tendsto (fun N => ∫⁻ ω, ‖f N ω - g ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun k => f (ns k) ω) atTop (𝓝 (g ω)) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae ?_
  refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hb : ∀ N, P {ω | ε ≤ edist (f N ω) (g ω)} ≤ (∫⁻ ω, ‖f N ω - g ω‖ₑ ^ 2 ∂P) / ε ^ 2 := by
    intro N
    refine le_trans (measure_mono fun ω hω => ?_)
      (meas_ge_le_lintegral_div (((hf N).sub hg).enorm.pow_const 2) hε2 (ENNReal.pow_ne_top hεt))
    simp only [mem_setOf_eq, edist_eq_enorm_sub] at hω ⊢
    exact pow_le_pow_left₀ bot_le hω 2
  have h' := ENNReal.Tendsto.div_const h (Or.inr hε2)
  rw [ENNReal.zero_div] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => bot_le) hb

/-- The cumulative energy is left-continuous: if it exceeds `n` at `r > 0`, it already exceeds
`n` strictly before `r`. -/
lemma qq_left (G : ℝ≥0 → Ω → ℝ) (ω : Ω) {r : ℝ≥0} (hr : 0 < r) {n : ℝ≥0∞}
    (h : n < Cut.qq G r ω) : ∃ s < r, n < Cut.qq G s ω := by
  obtain ⟨u, hu, hu1, hu2⟩ := exists_seq_strictMono_tendsto' hr
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  have hsub : Ico (0:ℝ) r ⊆ ⋃ k, Icc (0:ℝ) (u k) := by
    intro x hx
    have hx' : x.toNNReal < r := (Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2
    obtain ⟨k, hk⟩ := (hu2.eventually (lt_mem_nhds hx')).exists
    refine mem_iUnion.2 ⟨k, hx.1, ?_⟩
    have := (Real.toNNReal_lt_iff_lt_coe hx.1).1 hk
    exact this.le
  have hq : Cut.qq G r ω ≤ ⨆ k, Cut.qq G (u k) ω := by
    calc Cut.qq G r ω = ∫⁻ x in Ico (0:ℝ) r, f x := by
          rw [Cut.qq]; exact (setLIntegral_congr Ico_ae_eq_Icc).symm
      _ ≤ ∫⁻ x in ⋃ k, Icc (0:ℝ) (u k), f x := lintegral_mono_set hsub
      _ = ⨆ k, ∫⁻ x in Icc (0:ℝ) (u k), f x := by
          rw [← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Icc),
            Monotone.measure_iUnion (fun k k' h => Icc_subset_Icc le_rfl
              (by exact_mod_cast hu.monotone h))]
          exact iSup_congr fun k => withDensity_apply _ measurableSet_Icc
      _ = ⨆ k, Cut.qq G (u k) ω := rfl
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 (lt_of_lt_of_le h hq)
  exact ⟨u k, (hu1 k).2, hk⟩

end Conv
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ₀_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma dh_strictMono (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMono (deriv (M.h θ s)) := by
  have hΛ := Λ₀_pos M hM
  apply strictMono_of_deriv_pos
  intro α
  exact lt_of_lt_of_le (by positivity) (hM.h_deriv2 θ s hs α).1

lemma dh_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    deriv (M.h θ s) 0 = 0 := by
  have hmin : IsLocalMin (M.h θ s) 0 := Filter.Eventually.of_forall (fun α => by
    rw [hM.h_zero θ s hs]; exact hM.h_nonneg θ s hs α)
  exact hmin.deriv_eq_zero

lemma Ih_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.Ih θ s 0 = 0 := by
  have hinj := (dh_strictMono M hM θ hs).injective
  unfold Model.Ih
  conv_lhs => rw [← dh_zero M hM θ hs]
  exact Function.leftInverse_invFun hinj 0

lemma H_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.H θ s 0 = 0 := by
  unfold Model.H
  rw [Ih_zero M hM θ hs, hM.h_zero θ s hs]; ring

lemma f_strictMonoOn (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMonoOn (M.f θ s) (Iic M.C₀) := by
  have hΛ := Λ₀_pos M hM
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
  · exact (hM.f_diff θ s hs).1.continuous.continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    exact lt_of_lt_of_le (by positivity) (hM.f_deriv_ge θ s hs x (le_of_lt hx))

/-- `f'(η) ≥ f'(C₀) + (C₀ - η)/Λ₀` for `η ≤ C₀`. -/
lemma df_lower (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    deriv (M.f θ s) M.C₀ + (M.C₀ - η) / M.Λ₀ ≤ deriv (M.f θ s) η := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set g : ℝ → ℝ := fun y => deriv (M.f θ s) y + y / M.Λ₀ with hg
  have hgd : ∀ y, HasDerivAt g (deriv (deriv (M.f θ s)) y + 1 / M.Λ₀) y := by
    intro y
    have h1 := (hd2 y).hasDerivAt
    have h2 := (hasDerivAt_id y).div_const M.Λ₀
    have := h1.add h2
    simp only [id] at this
    exact this
  have hanti : AntitoneOn g (Iic M.C₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hgd y).continuousAt).continuousOn
    · exact fun y _ => (hgd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hgd y).deriv]
      have := hM.f_deriv2_le θ s hs y (le_of_lt hy)
      have : -1 / M.Λ₀ + 1 / M.Λ₀ = 0 := by ring
      linarith
  have := hanti hη (le_refl M.C₀) hη
  simp only [g] at this
  have e : (M.C₀ - η) / M.Λ₀ = M.C₀ / M.Λ₀ - η / M.Λ₀ := by ring
  linarith

/-- Quadratic bound: `f(η) ≤ f(C₀) - (C₀ - η)^2 / (2 Λ₀)` for `η ≤ C₀`. -/
lemma f_quad (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.f θ s η ≤ M.f θ s M.C₀ - (M.C₀ - η) ^ 2 / (2 * M.Λ₀) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set ψ : ℝ → ℝ := fun y => M.f θ s y + (M.C₀ - y) ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.f θ s) y - (M.C₀ - y) / M.Λ₀) y := by
    intro y
    have h1 := (hd1 y).hasDerivAt
    have h2 : HasDerivAt (fun y => (M.C₀ - y) ^ 2 / (2 * M.Λ₀))
        (2 * (M.C₀ - y) ^ 1 * (-1) / (2 * M.Λ₀)) y := by
      have := ((hasDerivAt_id y).const_sub M.C₀).pow 2
      simpa using this.div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact (h1.add h2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn ψ (Iic M.C₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt).continuousOn
    · exact fun y _ => (hψd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hψd y).deriv]
      have h1 := df_lower M hM θ hs (le_of_lt hy)
      have h2 := hM.f_deriv_ge θ s hs M.C₀ le_rfl
      have : 0 < 1 / M.Λ₀ := by positivity
      linarith
  have := hmono hη (le_refl M.C₀) hη
  simp only [ψ, sub_self] at this
  have h0 : (0:ℝ) ^ 2 / (2 * M.Λ₀) = 0 := by simp
  linarith

lemma f_continuous (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    Continuous (M.f θ s) := (hM.f_diff θ s hs).1.continuous

/-- Existence of a preimage `η ≤ C₀` of any `y ≤ f(C₀)`. -/
lemma f_surj (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : ∃ η, η ≤ M.C₀ ∧ M.f θ s η = y := by
  have hΛ := Λ₀_pos M hM
  set η₀ := M.C₀ - Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) with hη₀
  have hsq : 0 ≤ Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) := Real.sqrt_nonneg _
  have hle : η₀ ≤ M.C₀ := by linarith
  have hfη₀ : M.f θ s η₀ ≤ y := by
    have := f_quad M hM θ hs hle
    have e : (M.C₀ - η₀) ^ 2 = 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
      rw [hη₀, sub_sub_cancel, Real.sq_sqrt (by nlinarith)]
    rw [e] at this
    have : 2 * M.Λ₀ * (M.f θ s M.C₀ - y) / (2 * M.Λ₀) = M.f θ s M.C₀ - y := by
      field_simp
    linarith
  obtain ⟨η, hη, hfη⟩ := intermediate_value_Icc hle (f_continuous M hM θ hs).continuousOn
    ⟨hfη₀, hy⟩
  exact ⟨η, hη.2, hfη⟩

lemma If_spec (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : M.If θ s y ≤ M.C₀ ∧ M.f θ s (M.If θ s y) = y := by
  obtain ⟨η, hη, hfη⟩ := f_surj M hM θ hs hy
  refine ⟨(Function.invFun (fun η : Set.Iic M.C₀ => M.f θ s η) y).2, ?_⟩
  have := @Function.invFun_eq (Set.Iic M.C₀) ℝ ⟨⟨M.C₀, Set.mem_Iic.mpr le_rfl⟩⟩
    (fun η : Set.Iic M.C₀ => M.f θ s η) y ⟨⟨η, hη⟩, hfη⟩
  exact this

lemma If_sq (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) :
    (M.C₀ - M.If θ s y) ^ 2 ≤ 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  have := f_quad M hM θ hs h1
  rw [h2] at this
  have h3 : (M.C₀ - M.If θ s y) ^ 2 / (2 * M.Λ₀) ≤ M.f θ s M.C₀ - y := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h3

lemma If_le_iff (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y a : ℝ}
    (hy : y ≤ M.f θ s M.C₀) (ha : a ≤ M.C₀) :
    M.If θ s y ≤ a ↔ y ≤ M.f θ s a := by
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  conv_rhs => rw [← h2]
  exact ((f_strictMonoOn M hM θ hs).le_iff_le h1 ha).symm


/-! ### The deterministic contract (3.6) -/

section Eta
variable (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ)

/-- `ε_n = (L̄ - x)/n`. -/
noncomputable def eps : ℝ := (M.Lbar θ t - x) / n

lemma eps_nonneg (hx : x ≤ M.Lbar θ t) : 0 ≤ eps M θ t x n := by
  unfold eps; apply div_nonneg <;> [linarith; positivity]

lemma eta_b1 {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s < t + eps M θ t x n) :
    M.eta36 θ t x n s = M.If θ s (M.f θ s M.C₀ - n) := by
  unfold Model.eta36; rw [if_pos ⟨h1, h2⟩]

lemma eta_b2 {s : ℝ} (h1 : (t:ℝ) + eps M θ t x n ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s = M.C₀ := by
  unfold Model.eta36
  rw [if_neg (fun h => by unfold eps at h1; linarith [h.2]), if_pos ⟨h1, h2⟩]

lemma s_mem_of (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) : s ∈ Icc (0:ℝ) M.T :=
  ⟨le_trans (NNReal.coe_nonneg t) h1, by linarith⟩

lemma f_eta_b1 (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) :
    M.f θ s (M.eta36 θ t x n s) = M.f θ s M.C₀ - n := by
  rw [eta_b1 M θ t x n h1 h2]
  exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h2) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2

lemma eta_le (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s ≤ M.C₀ := by
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  · rw [eta_b2 M θ t x n h h2]

lemma eta_ge (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.C₀ - Real.sqrt (2 * M.Λ₀ * n) ≤ M.eta36 θ t x n s := by
  have hΛ := Λ₀_pos M hM
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    have hs := s_mem_of M θ t x n hε h1 h
    have hy : M.f θ s M.C₀ - n ≤ M.f θ s M.C₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq := If_sq M hM θ hs hy
    have h3 : M.C₀ - M.If θ s (M.f θ s M.C₀ - n) ≤ Real.sqrt (2 * M.Λ₀ * n) := by
      rw [show M.f θ s M.C₀ - (M.f θ s M.C₀ - n) = (n:ℝ) by ring] at hsq
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  · rw [eta_b2 M θ t x n h h2]
    linarith [Real.sqrt_nonneg (2 * M.Λ₀ * n)]

lemma If_measSet (hM : M.A22) (A : Set ℝ) (hA : MeasurableSet A) (hAT : A ⊆ Icc (0:ℝ) M.T) (g : ℝ → ℝ)
    (hg : Measurable g) (hgle : ∀ s ∈ A, g s ≤ M.f θ s M.C₀) (a : ℝ) :
    MeasurableSet (A ∩ {s | M.If θ s (g s) ≤ a}) := by
  by_cases ha : M.C₀ ≤ a
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      intro hs; exact le_trans (If_spec M hM θ (hAT hs) (hgle s hs)).1 ha
    rw [this]; exact hA
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A ∩ {s | g s ≤ M.f θ s a} := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_congr_right_iff]
      intro hs; exact If_le_iff M hM θ (hAT hs) (hgle s hs) (le_of_lt (not_le.1 ha))
    rw [this]
    refine hA.inter (measurableSet_le hg ?_)
    exact hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma f_meas_s (hM : M.A22) {a : ℝ} : Measurable (fun s => M.f θ s a) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma eta_measurable (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    Measurable (fun s : ℝ => M.eta36 θ t x n s) := by
  apply measurable_of_Iic
  intro a
  set e := eps M θ t x n with he
  have key : (fun s : ℝ => M.eta36 θ t x n s) ⁻¹' Iic a =
      (Ico (t:ℝ) (t + e) ∩ {s | M.If θ s (M.f θ s M.C₀ - n) ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ Icc ((t:ℝ) + e) M.T) ∩ {_s | M.C₀ ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ (Icc ((t:ℝ) + e) M.T)ᶜ) ∩ {_s | (0:ℝ) ≤ a}) := by
    ext s
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ico, mem_Icc, mem_compl_iff,
      mem_setOf_eq, Model.eta36, he, eps]
    split_ifs <;> tauto
  rw [key]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
  · refine If_measSet M θ hM _ measurableSet_Ico ?_ _ ?_ ?_ a
    · intro s hs; exact s_mem_of M θ t x n hε hs.1 hs.2
    · exact (f_meas_s M θ hM).sub measurable_const
    · intro s _; linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc).inter
      (by by_cases h : M.C₀ ≤ a <;> simp [h])
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc.compl).inter
      (by by_cases h : (0:ℝ) ≤ a <;> simp [h])


lemma f_eta_eq (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {r : ℝ} (h1 : (t:ℝ) ≤ r)
    (h2 : r ≤ M.T) :
    M.f θ r (M.eta36 θ t x n r) =
      M.f θ r M.C₀ - (if r < t + eps M θ t x n then (n:ℝ) else 0) := by
  split_ifs with h
  · exact f_eta_b1 M θ t x n hM hε h1 h
  · rw [eta_b2 M θ t x n (not_lt.1 h) h2]; ring

lemma f_C₀_bound (hM : M.A22) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : |M.f θ r M.C₀| ≤ M.Λ₀ := by
  have hΛ := Λ₀_pos M hM
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  have : 0 < 1 / M.Λ₀ := by positivity
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  rw [abs_le]; constructor <;> linarith

lemma intOn_fC₀ (hM : M.A22) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r M.C₀) (Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (f_meas_s M θ hM).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr =>
    by rw [Real.norm_eq_abs]; exact f_C₀_bound M θ hM ⟨le_trans ha hr.1, le_trans hr.2 hb⟩

lemma intOn_feta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {a b : ℝ} (ha : (t:ℝ) ≤ a)
    (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc a b) := by
  have hmeas : Measurable (fun r => M.f θ r (M.eta36 θ t x n r)) :=
    hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk (eta_measurable M θ t x n hM hε)))
  refine Measure.integrableOn_of_bounded (M := M.Λ₀ + n) (by simp) hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have hr1 : (t:ℝ) ≤ r := le_trans ha hr.1
  have hr2 : r ≤ M.T := le_trans hr.2 hb
  rw [Real.norm_eq_abs, f_eta_eq M θ t x n hM hε hr1 hr2]
  have hb' := f_C₀_bound M θ hM ⟨le_trans (NNReal.coe_nonneg t) hr1, hr2⟩
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> rw [abs_le] at hb' ⊢ <;> constructor <;> linarith [hb'.1, hb'.2]

lemma int_f_eta (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ}
    (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
      (∫ r in Icc (t:ℝ) s, M.f θ r M.C₀) - n * (min s (t + eps M θ t x n) - t) := by
  set e := eps M θ t x n with he
  have he0 : 0 ≤ e := eps_nonneg M θ t x n hx
  rcases lt_or_ge s (t + e) with hs | hs
  · rw [min_eq_left hs.le]
    have : ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t:ℝ) s, (M.f θ r M.C₀ - n) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      exact f_eta_b1 M θ t x n hM hε hr.1 (lt_of_le_of_lt hr.2 hs)
    have h3 := integral_sub (μ := volume.restrict (Icc (t:ℝ) s)) (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2)
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [this, h3, setIntegral_const, Real.volume_real_Icc_of_le h1, smul_eq_mul]
    ring
  · rw [min_eq_right hs]
    have hU : Ico (t:ℝ) (t + e) ∪ Icc (t + e) s = Icc (t:ℝ) s :=
      Set.Ico_union_Icc_eq_Icc (by linarith) hs
    have hD : Disjoint (Ico (t:ℝ) (t + e)) (Icc (t + e) s) :=
      Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.2, h2.1]
    have hI1 : IntegrableOn (fun r => M.f θ r M.C₀) (Ico (t:ℝ) (t + e)) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hI2 : IntegrableOn (fun r => M.f θ r M.C₀) (Icc (t + e) s) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    have hJ1 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Ico (t:ℝ) (t + e)) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hJ2 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc (t + e) s) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    rw [← hU, setIntegral_union hD measurableSet_Icc hJ1 hJ2, setIntegral_union hD measurableSet_Icc hI1 hI2]
    have e1 : ∫ r in Ico (t:ℝ) (t + e), M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Ico (t:ℝ) (t + e), (M.f θ r M.C₀ - n) :=
      setIntegral_congr_fun measurableSet_Ico fun r hr => f_eta_b1 M θ t x n hM hε hr.1 hr.2
    have e2 : ∫ r in Icc (t + e) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t + e) s, M.f θ r M.C₀ :=
      setIntegral_congr_fun measurableSet_Icc fun r hr => by
        rw [eta_b2 M θ t x n hr.1 (le_trans hr.2 h2)]
    have h3 := integral_sub (μ := volume.restrict (Ico (t:ℝ) (t + e))) hI1
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [e1, e2, h3, setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
    ring

end Eta

end L34
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace L25

open L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma dh_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    |a| / M.Λ₀ ≤ |deriv (M.h θ s) a| ∧ |deriv (M.h θ s) a| ≤ M.Λ₀ * |a| := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  -- g(a) = Λ₀ a - h'(a) and k(a) = h'(a) - a/Λ₀ are monotone
  have hg : Monotone (fun a => M.Λ₀ * a - deriv (M.h θ s) a) := by
    apply monotone_of_deriv_nonneg
    · exact ((differentiable_id.const_mul _).sub hd2)
    · intro y
      have h1 : HasDerivAt (fun a => M.Λ₀ * a - deriv (M.h θ s) a)
          (M.Λ₀ * 1 - deriv (deriv (M.h θ s)) y) y :=
        ((hasDerivAt_id y).const_mul M.Λ₀).sub (hd2 y).hasDerivAt
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).2]
  have hk : Monotone (fun a => deriv (M.h θ s) a - a / M.Λ₀) := by
    apply monotone_of_deriv_nonneg
    · exact hd2.sub (differentiable_id.div_const _)
    · intro y
      have h1 : HasDerivAt (fun a => deriv (M.h θ s) a - a / M.Λ₀)
          (deriv (deriv (M.h θ s)) y - 1 / M.Λ₀) y :=
        (hd2 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).1]
  have h0 := dh_zero M hM θ hs
  rcases le_total 0 a with ha | ha
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : 0 ≤ a / M.Λ₀ := div_nonneg ha hΛ.le
    rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : a / M.Λ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hΛ.le
    rw [abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    have e : -a / M.Λ₀ = -(a / M.Λ₀) := by ring
    rw [e]
    constructor <;> nlinarith

lemma dh_surj (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    ∃ a, deriv (M.h θ s) a = z := by
  have hΛ := Λ₀_pos M hM
  have hcont : Continuous (deriv (M.h θ s)) := (hM.h_diff θ s hs).2.continuous
  have hmono := dh_strictMono M hM θ hs
  have h0 := dh_zero M hM θ hs
  -- at a = Λ₀ |z| the derivative is ≥ |z|, at a = -Λ₀ |z| it is ≤ -|z|
  have hp : z ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
    have := (dh_bounds M θ hM hs (M.Λ₀ * |z|)).1
    have hpos : 0 ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
      rw [← h0]; exact hmono.monotone (by positivity)
    rw [abs_of_nonneg hpos, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [le_abs_self z]
  have hn : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ z := by
    have := (dh_bounds M θ hM hs (-(M.Λ₀ * |z|))).1
    have hneg : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ 0 := by
      rw [← h0]; exact hmono.monotone (by
        have : 0 ≤ M.Λ₀ * |z| := by positivity
        linarith)
    rw [abs_of_nonpos hneg, abs_neg, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [neg_abs_le z]
  have hle : -(M.Λ₀ * |z|) ≤ M.Λ₀ * |z| := by
    have : 0 ≤ M.Λ₀ * |z| := by positivity
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hn, hp⟩
  exact ⟨a, ha⟩

lemma dh_Ih (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    deriv (M.h θ s) (M.Ih θ s z) = z :=
  Function.invFun_eq (dh_surj M θ hM hs z)

lemma Ih_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    |M.Ih θ s z| ≤ M.Λ₀ * |z| := by
  have hΛ := Λ₀_pos M hM
  have := (dh_bounds M θ hM hs (M.Ih θ s z)).1
  rw [dh_Ih M θ hM hs z, div_le_iff₀ hΛ] at this
  linarith

lemma h_lower (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    a ^ 2 / (2 * M.Λ₀) ≤ M.h θ s a := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  set ψ : ℝ → ℝ := fun a => M.h θ s a - a ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.h θ s) y - y / M.Λ₀) y := by
    intro y
    have h2 : HasDerivAt (fun a => a ^ 2 / (2 * M.Λ₀)) (2 * y ^ 1 * 1 / (2 * M.Λ₀)) y := by
      simpa using ((hasDerivAt_id y).pow 2).div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact ((hd1 y).hasDerivAt.sub h2).congr_deriv (by field_simp)
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt
  have hdiff : Differentiable ℝ ψ := fun y => (hψd y).differentiableAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hM.h_zero θ s hs]
  have hb := fun y => dh_bounds M θ hM hs y
  have key : 0 ≤ ψ a := by
    rcases le_total 0 a with ha | ha
    · have hm : MonotoneOn ψ (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Ici] at hy
        rw [(hψd y).deriv]
        have hy0 : 0 ≤ y := le_of_lt hy
        have hpos : 0 ≤ deriv (M.h θ s) y := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonneg hy0, abs_of_nonneg hpos] at this
        linarith
      have := hm (le_refl (0:ℝ)) ha ha
      rwa [hψ0] at this
    · have hm : AntitoneOn ψ (Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Iic] at hy
        rw [(hψd y).deriv]
        have hy0 : y ≤ 0 := le_of_lt hy
        have hneg : deriv (M.h θ s) y ≤ 0 := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonpos hy0, abs_of_nonpos hneg] at this
        have e : -y / M.Λ₀ = -(y / M.Λ₀) := by ring
        linarith
      have := hm ha (le_refl (0:ℝ)) ha
      rwa [hψ0] at this
  simp only [ψ] at key
  linarith

/-- `|z|² ≤ 2 Λ₀³ h(I^h(z))`. -/
lemma z_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    z ^ 2 ≤ 2 * M.Λ₀ ^ 3 * M.h θ s (M.Ih θ s z) := by
  have hΛ := Λ₀_pos M hM
  set a := M.Ih θ s z
  have h1 := (dh_bounds M θ hM hs a).2
  rw [dh_Ih M θ hM hs z] at h1
  have h2 := h_lower M θ hM hs a
  have h3 : z ^ 2 ≤ M.Λ₀ ^ 2 * a ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg z) h1
    rw [← sq_abs z, ← sq_abs a]; nlinarith [sq_abs z, sq_abs a]
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- `C₀ - η ≤ Λ₀ (f(C₀) - f(η))` for `η ≤ C₀`. -/
lemma C₀_sub_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.C₀ - η ≤ M.Λ₀ * (M.f θ s M.C₀ - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, -⟩ := hM.f_diff θ s hs
  have hm : MonotoneOn (fun y => M.f θ s y - y / M.Λ₀) (Iic M.C₀) := by
    have hd : ∀ y, HasDerivAt (fun y => M.f θ s y - y / M.Λ₀) (deriv (M.f θ s) y - 1 / M.Λ₀) y :=
      fun y => (hd1 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Iic] at hy
    rw [(hd y).deriv]
    linarith [hM.f_deriv_ge θ s hs y (le_of_lt hy)]
  have := hm hη (le_refl M.C₀) hη
  simp only at this
  have e : (M.C₀ - η) = M.Λ₀ * (M.C₀ / M.Λ₀ - η / M.Λ₀) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hΛ.le

/-- `η² ≤ (2 C₀² + 4 Λ₀)(1 - f(η))` for `η ≤ C₀`. -/
lemma eta_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    η ^ 2 ≤ (2 * M.C₀ ^ 2 + 4 * M.Λ₀) * (1 - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  have hq := f_quad M hM θ hs hη
  have hfC := hM.f_le θ s hs M.C₀ le_rfl
  have hfη := hM.f_le θ s hs η hη
  have : 0 < 1 / M.Λ₀ := by positivity
  have e : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  have h1 : (M.C₀ - η) ^ 2 ≤ 2 * M.Λ₀ * (- M.f θ s η) := by
    have : (M.C₀ - η) ^ 2 / (2 * M.Λ₀) ≤ - M.f θ s η := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : η ^ 2 ≤ 2 * M.C₀ ^ 2 + 2 * (M.C₀ - η) ^ 2 := by nlinarith [sq_nonneg (M.C₀ + (M.C₀ - η))]
  have h3 : 0 ≤ 2 * M.C₀ ^ 2 := by positivity
  nlinarith

end L25
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace R35

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Lbar_le_zero (hM : M.A22) (θ : Θ) {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ M.T) : M.Lbar θ a ≤ 0 := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT]
  refine setIntegral_nonpos measurableSet_Ioc fun r hr => ?_
  have := hM.f_le θ r ⟨ha.trans hr.1.le, hr.2⟩ M.C₀ le_rfl
  have hp : 0 < 1 / M.Λ₀ := by have := L34.Λ₀_pos M hM; positivity
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  linarith

lemma Lund_ge (h31 : M.A31) (θ : Θ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) M.T) : -2 * M.Λ₀ ≤ M.Lund θ a := by
  have h1 := (h31.a27.R_bounds θ a ha).1
  have h2 := (abs_le.1 (h31.c_bdd θ a ha)).2
  unfold Model.Lund; linarith

lemma Lbar_eq_set (θ : Θ) {a : ℝ} (haT : a ≤ M.T) :
    M.Lbar θ a = ∫ r in Icc a M.T, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT, integral_Icc_eq_integral_Ioc]

/-- Remark 3.5 (deterministic part): for `δ > 0` one index `n` and one bound `K` serve every
restart `(τ, X)` with `τ ≤ T − δ` and `L̲^θ_τ ≤ X ≤ L̄^θ_τ`. -/
theorem uniform (hM : M.A22) (h31 : M.A31) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ K : ℝ, 0 < n ∧ ∀ (θ : Θ) (τ : ℝ≥0) (X : ℝ), (τ : ℝ) ≤ M.T - δ →
      M.Lund θ τ ≤ X → X ≤ M.Lbar θ τ →
      (τ : ℝ) + (M.Lbar θ τ - X) / n < M.T ∧
      (∀ s : ℝ, (τ : ℝ) ≤ s → s ≤ M.T → -K ≤ M.eta36 θ τ X n s ∧ M.eta36 θ τ X n s ≤ M.C₀) ∧
      ∫ s in Icc (τ : ℝ) M.T, M.f θ s (M.eta36 θ τ X n s) = X := by
  have hΛ := L34.Λ₀_pos M hM
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M.Λ₀ / δ)
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
  refine ⟨n, |M.C₀| + Real.sqrt (2 * M.Λ₀ * n), Nat.cast_pos.1 hn0, ?_⟩
  intro θ τ X hτ hX1 hX2
  have hτ0 : (τ : ℝ) ∈ Icc (0:ℝ) M.T := ⟨τ.2, by linarith⟩
  have hgap : M.Lbar θ τ - X ≤ 2 * M.Λ₀ := by
    have := Lbar_le_zero M hM θ hτ0.1 hτ0.2
    have := Lund_ge M h31 θ hτ0
    linarith
  have hε : (M.Lbar θ τ - X) / n < δ := by
    rw [div_lt_iff₀ hn0]
    have : 2 * M.Λ₀ < δ * n := by
      have h' := hn; rw [div_lt_iff₀ hδ] at h'; linarith
    linarith
  have hεT : (τ : ℝ) + L34.eps M θ τ X n ≤ M.T := by unfold L34.eps; linarith
  refine ⟨by linarith, fun s h1 h2 => ⟨?_, L34.eta_le M θ τ X n hM hεT h1 h2⟩, ?_⟩
  · have := L34.eta_ge M θ τ X n hM hεT h1 h2
    have := neg_abs_le M.C₀
    linarith
  · rw [L34.int_f_eta M θ τ X n hM hX2 hεT hτ0.2 le_rfl, min_eq_right hεT,
      ← Lbar_eq_set M θ hτ0.2]
    unfold L34.eps
    field_simp
    ring
end R35
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q36

lemma amgm {l a : ℝ} (hl : 0 < l) : a ≤ (l * a ^ 2 + 1 / l) / 2 := by
  have key : l * ((l * a ^ 2 + 1 / l) / 2) = ((l * a) ^ 2 + 1) / 2 := by field_simp
  have h2 : l * a ≤ l * ((l * a ^ 2 + 1 / l) / 2) := by
    rw [key]; nlinarith [sq_nonneg (l * a - 1)]
  exact le_of_mul_le_mul_left h2 hl

lemma pt {l Λ K C0 z e ih : ℝ} (hl : 0 < l) (hΛ : 0 ≤ Λ) (hK1 : 1 ≤ K) (hKΛ : Λ ^ 2 ≤ K)
    (hih : |ih| ≤ Λ * |z|) (he : e ≤ C0) :
    |ih - e| ≤ (l * K / 2) * ((z ^ 2 + C0 - e) + e ^ 2) + 1 / l := by
  have h1 := amgm (a := Λ * |z|) hl
  have h2 := amgm (a := |e|) hl
  have h3 : |ih - e| ≤ Λ * |z| + |e| := (abs_sub _ _).trans (by linarith)
  have hz : (Λ * |z|) ^ 2 = Λ ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]
  have he2 : |e| ^ 2 = e ^ 2 := sq_abs e
  rw [hz] at h1; rw [he2] at h2
  have h4 : Λ ^ 2 * z ^ 2 + e ^ 2 ≤ K * ((z ^ 2 + C0 - e) + e ^ 2) := by
    have := sq_nonneg z; have := sq_nonneg e
    nlinarith
  have h5 : l * (Λ ^ 2 * z ^ 2 + e ^ 2) ≤ l * (K * ((z ^ 2 + C0 - e) + e ^ 2)) :=
    mul_le_mul_of_nonneg_left h4 hl.le
  nlinarith

theorem reward_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T,
            ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω|
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * Real.sqrt (((M.T : ℝ) - t) *
              (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) := by
  obtain ⟨C2, hC2, h25⟩ := lemma_2_5 T C₀ Λ₀
  set K : ℝ := max (Λ₀ ^ 2) 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  refine ⟨Real.sqrt (2 * K * C2), by positivity, ?_⟩
  intro Θ _ M hT hC hΛ hM Ω _ S θ t x ht hx η Z hA I hI
  obtain ⟨h1, h2⟩ := h25 M hT hC hΛ hM S θ t x ht hx η Z hA I hI
  have hA' := hA
  obtain ⟨J, ⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, _⟩, _⟩ := hA'
  have hΛp := L34.Λ₀_pos M hM
  have hKΛ : M.Λ₀ ^ 2 ≤ K := by rw [hΛ]; exact le_max_left _ _
  -- the Girsanov measure is a probability measure
  set K' : ℝ := max (max Kz 0) M.Λ₀ with hK'
  have hZK : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K' * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω,
      |M.alpha (fun _ _ => θ) Z r ω| ≤ K' * |Z r ω| := fun r _ hr ω =>
    (L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hQprob : IsProbabilityMeasure (M.girsanov S t (M.alpha (fun _ _ => θ) Z) I) :=
    (girsanov_bmo_mean_zero S t M.T ht.le Z _ J I K' hZK hαZ hJ hI).1
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) Z) I with hQ
  -- constants
  have ht' : (t : ℝ) < M.T := by exact_mod_cast ht
  have hLbar0 := R35.Lbar_le_zero M hM θ (NNReal.coe_nonneg t) ht'.le
  set b : ℝ := (M.T : ℝ) - t with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  set Sm : ℝ := M.Lbar θ t - x + ((M.T : ℝ) - t - x) with hSm
  have hS0 : 0 < Sm := by rw [hSm]; linarith
  set u : ℝ := K * C2 * Sm with hu
  have hu0 : 0 < u := by positivity
  set l : ℝ := Real.sqrt (2 * b / u) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l ^ 2 = 2 * b / u := Real.sq_sqrt (by positivity)
  set c : ℝ := l * K / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  -- measurability
  have hj1 : Measurable (fun p : ℝ × Ω => ENNReal.ofReal
      ((Z (min p.1.toNNReal M.T) p.2) ^ 2 + M.C₀ - η (min p.1.toNNReal M.T) p.2)) :=
    ENNReal.measurable_ofReal.comp ((((Conv.prog_joint hZp M.T).measurable.pow_const 2).add_const _).sub
      (Conv.prog_joint hηp M.T).measurable)
  have hj2 : Measurable (fun p : ℝ × Ω => ENNReal.ofReal ((η (min p.1.toNNReal M.T) p.2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((Conv.prog_joint hηp M.T).measurable.pow_const 2)
  set F1 : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (t : ℝ) M.T,
    ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) with hF1
  set F2 : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (t : ℝ) M.T,
    ENNReal.ofReal ((η r.toNNReal ω) ^ 2) with hF2
  have hF1m : Measurable F1 := by
    have := hj1.lintegral_prod_left' (μ := volume.restrict (Icc (t : ℝ) M.T))
    convert this using 1
    funext ω
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [Conv.min_toNNReal hr.2]
  -- pointwise bound
  have hpt : ∀ ω, ∀ r ∈ Icc (t : ℝ) M.T,
      ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| ≤
        ENNReal.ofReal c * (ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
          + ENNReal.ofReal ((η r.toNNReal ω) ^ 2)) + ENNReal.ofReal (1 / l) := by
    intro ω r hr
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2⟩
    have htr : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0.1).2 hr.1
    have hrT : r.toNNReal ≤ M.T := by
      rw [← Real.toNNReal_coe (r := M.T)]; exact Real.toNNReal_le_toNNReal hr.2
    have hηr := (hηb r.toNNReal htr hrT ω).2
    have hp := pt (l := l) (K := K) (C0 := M.C₀) hl0 hΛp.le hK1 hKΛ
      (L25.Ih_bound M θ hM hr0 (Z r.toNNReal ω)) hηr
    have hq1 : 0 ≤ (Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω := by nlinarith [sq_nonneg (Z r.toNNReal ω)]
    rw [← ENNReal.ofReal_add hq1 (sq_nonneg _), ← ENNReal.ofReal_mul hc0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hp
  -- integrate in time
  have hinner : ∀ ω, ∫⁻ r in Icc (t : ℝ) M.T,
      ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| ≤
        ENNReal.ofReal c * (F1 ω + F2 ω) + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
    intro ω
    have hae1 : AEMeasurable (fun r : ℝ => ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω))
        (volume.restrict (Icc (t : ℝ) M.T)) := by
      refine (hj1.comp (measurable_id.prodMk (measurable_const (a := ω)))).aemeasurable.congr
        ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_))
      simp only [Function.comp, id, Conv.min_toNNReal hr.2]
    calc ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω|
        ≤ ∫⁻ r in Icc (t : ℝ) M.T, (ENNReal.ofReal c *
            (ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
              + ENNReal.ofReal ((η r.toNNReal ω) ^ 2)) + ENNReal.ofReal (1 / l)) :=
          setLIntegral_mono' measurableSet_Icc (hpt ω)
      _ = ENNReal.ofReal c * (F1 ω + F2 ω) + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' hae1, lintegral_const, Measure.restrict_apply_univ,
            Real.volume_Icc]
  -- integrate in ω
  calc ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω| ∂volume ∂Q
      ≤ ∫⁻ ω, (ENNReal.ofReal c * (F1 ω + F2 ω) + ENNReal.ofReal (1 / l) * ENNReal.ofReal b) ∂Q :=
        lintegral_mono hinner
    _ = ENNReal.ofReal c * (∫⁻ ω, F1 ω ∂Q + ∫⁻ ω, F2 ω ∂Q)
          + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hF1m, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (C2 * (M.Lbar θ t - x))
          + ENNReal.ofReal (C2 * ((M.T : ℝ) - t - x)))
          + ENNReal.ofReal (1 / l) * ENNReal.ofReal b := by
        gcongr
    _ = ENNReal.ofReal (c * (C2 * Sm) + 1 / l * b) := by
        have hA0 : 0 ≤ C2 * (M.Lbar θ t - x) := by have := sub_nonneg.2 hx; positivity
        have hB0 : 0 ≤ C2 * ((M.T : ℝ) - t - x) := by
          apply mul_nonneg hC2.le; linarith
        rw [← ENNReal.ofReal_add hA0 hB0, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [hSm]; ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        -- c * C2 * Sm = l * u / 2 and b / l = l * u / 2
        have e1 : c * (C2 * Sm) = l * u / 2 := by rw [hc, hu]; ring
        have e2 : 1 / l * b = l * u / 2 := by
          field_simp
          have : l ^ 2 * u = 2 * b := by rw [hl2]; field_simp
          nlinarith [this]
        rw [e1, e2]
        have hsq : Real.sqrt (2 * K * C2) * Real.sqrt (b * Sm) = Real.sqrt (2 * b * u) := by
          rw [← Real.sqrt_mul (by positivity), hu]; congr 1; ring
        rw [hsq]
        have hlu : l * u = Real.sqrt (2 * b * u) := by
          rw [hl, show 2 * b * u = (2 * b / u) * u ^ 2 by field_simp]
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
        linarith
end Q36
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61e

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- `λ (f + H) ≤ ½ α² − ½ (α − λ z)²` with `α = I^h(z)`, `λ = Λ₀⁻³`. -/
lemma drift_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) (z : ℝ) :
    (1 / M.Λ₀ ^ 3) * (M.f θ s η + M.H θ s z) ≤
      (1 / 2) * (M.Ih θ s z) ^ 2 - (1 / 2) * (M.Ih θ s z - (1 / M.Λ₀ ^ 3) * z) ^ 2 := by
  have hΛ := L34.Λ₀_pos M hM
  have hz := L25.z_sq_le M θ hM hs z
  have hf := hM.f_le θ s hs η hη
  have hf0 : M.f θ s η ≤ 0 := hf.trans (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  unfold Model.H
  set a := M.Ih θ s z
  set l : ℝ := 1 / M.Λ₀ ^ 3 with hl
  have hl0 : 0 < l := by positivity
  have h1 : l * z ^ 2 ≤ 2 * M.h θ s a := by
    rw [hl, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hl0.le, mul_nonpos_of_nonneg_of_nonpos hl0.le hf0]

/-- (2.12): `0 ≤ H(θ; s, z) ≤ Λ₀ z² / 2`. -/
lemma H_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    0 ≤ M.H θ s z ∧ M.H θ s z ≤ M.Λ₀ * z ^ 2 / 2 := by
  have hΛ := L34.Λ₀_pos M hM
  have hza := L25.dh_Ih M θ hM hs z
  have hlow := L25.h_lower M θ hM hs (M.Ih θ s z)
  have hmono := L34.dh_strictMono M hM θ hs
  obtain ⟨hd1, -⟩ := hM.h_diff θ s hs
  have h0 := hM.h_zero θ s hs
  unfold Model.H
  set a := M.Ih θ s z with ha
  constructor
  · -- `h(a) ≤ a h'(a) = a z` by the mean value theorem and monotonicity of `h'`
    rcases lt_trichotomy 0 a with hpos | hzero | hneg
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) hpos hd1.continuous.continuousOn
        hd1.differentiableOn
      rw [h0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hcd
      have : deriv (M.h θ s) c ≤ z := hza ▸ hmono.monotone hc.2.le
      nlinarith
    · rw [← hzero, h0]; simp
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) hneg hd1.continuous.continuousOn
        hd1.differentiableOn
      rw [h0, zero_sub, zero_sub, eq_div_iff (by linarith)] at hcd
      have : z ≤ deriv (M.h θ s) c := hza ▸ hmono.monotone hc.1.le
      nlinarith
  · rw [div_le_iff₀ (by positivity)] at hlow
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith [sq_nonneg (a - M.Λ₀ * z)]

end Q61e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61h

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- Clamping a time into `[0, T]`. -/
def clampT (r : ℝ) : ℝ := max 0 (min r M.T)

lemma clampT_mem (r : ℝ) : clampT M r ∈ Icc (0:ℝ) M.T :=
  ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩

lemma clampT_eq {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : clampT M r = r := by
  unfold clampT; rw [min_eq_left hr.2, max_eq_right hr.1]

lemma measurable_clampT : Measurable (clampT M) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- `(s, z) ↦ I^h(θ; s, z)` is jointly measurable on `[0, T] × ℝ` (after clamping the time). -/
lemma Ih_meas (hM : M.A22) : Measurable (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) := by
  refine measurable_of_Iio fun x => ?_
  have hset : (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) ⁻¹' Iio x =
      {p : ℝ × ℝ | p.2 < deriv (M.h θ (clampT M p.1)) x} := by
    ext p
    simp only [mem_preimage, mem_Iio, mem_setOf_eq]
    have hs := clampT_mem M p.1
    have hmono := L34.dh_strictMono M hM θ hs
    rw [← hmono.lt_iff_lt, L25.dh_Ih M θ hM hs]
  rw [hset]
  have hdh : Measurable (fun p : ℝ × ℝ => deriv (M.h θ (clampT M p.1)) x) :=
    hM.dh_meas.comp (measurable_const.prodMk (((measurable_clampT M).comp measurable_fst).prodMk
      measurable_const))
  exact measurableSet_lt measurable_snd hdh

/-- The drift `r ↦ f(θ; r, η_r) + H(θ; r, Z_r)` of a fixed type is integrable on `[a, b] ⊆ [0, T]`
when `η` is bounded and `Z` is square integrable there. -/
lemma drift_int (hM : M.A22) {Ω : Type} (η Z : ℝ≥0 → Ω → ℝ) (ω : Ω) {a b : ℝ≥0} (hb : b ≤ M.T)
    (K : ℝ) (hηm : Measurable fun r : ℝ => η (min r.toNNReal M.T) ω)
    (hZm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω)
    (hηb : ∀ s : ℝ≥0, a ≤ s → s ≤ b → -K ≤ η s ω ∧ η s ω ≤ M.C₀)
    (hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (a : ℝ) b)) :
    IntegrableOn (M.drift θ η Z ω) (Icc (a : ℝ) b) := by
  have hΛ := L34.Λ₀_pos M hM
  -- a measurable function agreeing with the drift on `[a, b]`
  set e : ℝ → ℝ := fun r => η (min r.toNNReal M.T) ω with he
  set z : ℝ → ℝ := fun r => Z (min r.toNNReal M.T) ω with hz
  set φ : ℝ → ℝ := fun r => M.f θ (clampT M r) (e r) +
    (z r * M.Ih θ (clampT M r) (z r) - M.h θ (clampT M r) (M.Ih θ (clampT M r) (z r))) with hφ
  have hφm : Measurable φ := by
    have hc := measurable_clampT M
    have hI : Measurable (fun r => M.Ih θ (clampT M r) (z r)) :=
      (Ih_meas M θ hM).comp (measurable_id.prodMk hZm)
    refine (hM.f_meas.comp (measurable_const.prodMk (hc.prodMk hηm))).add
      ((hZm.mul hI).sub (hM.h_meas.comp (measurable_const.prodMk (hc.prodMk hI))))
  have hab : ∀ r ∈ Icc (a : ℝ) b, r ∈ Icc (0:ℝ) M.T := fun r hr =>
    ⟨(NNReal.coe_nonneg a).trans hr.1, hr.2.trans (by exact_mod_cast hb)⟩
  have hmin : ∀ r ∈ Icc (a : ℝ) b, min r.toNNReal M.T = r.toNNReal := fun r hr =>
    min_eq_left (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hab r hr).1]; exact (hab r hr).2)
  have heq : EqOn (M.drift θ η Z ω) φ (Icc (a : ℝ) b) := by
    intro r hr
    simp only [Model.drift, Model.H, hφ, he, hz, hmin r hr, clampT_eq M (hab r hr)]
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Icc
  -- domination
  set C : ℝ := |M.f θ 0 (-K)| + M.ρ M.T with hC
  refine Integrable.mono' ((integrableOn_const (C := C) (by simp)).add (hZ2.const_mul (M.Λ₀ / 2)))
    hφm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
  have hr0 := hab r hr
  rw [← heq hr]
  have hrnn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0.1
  have hηr := hηb r.toNNReal (by rw [← NNReal.coe_le_coe, hrnn]; exact hr.1)
    (by rw [← NNReal.coe_le_coe, hrnn]; exact hr.2)
  have hH := Q61e.H_bounds M θ hM hr0 (Z r.toNNReal ω)
  have hf := hM.f_le θ r hr0 _ hηr.2
  have hfmono : M.f θ r (-K) ≤ M.f θ r (η r.toNNReal ω) :=
    (L34.f_strictMonoOn M hM θ hr0).monotoneOn (hηr.1.trans hηr.2) hηr.2 hηr.1
  have hfu := hM.f_unif θ r hr0 0 ⟨le_rfl, by positivity⟩ (-K) (hηr.1.trans hηr.2)
  have hρ : M.ρ |r - 0| ≤ M.ρ M.T := by
    rw [sub_zero, abs_of_nonneg hr0.1]
    exact hM.modulus.mono hr0.1 (by positivity : (0:ℝ) ≤ M.T) hr0.2
  have hf0 : M.f θ r (η r.toNNReal ω) ≤ 0 := hf.trans (by
    rw [neg_div]; exact neg_nonpos.2 (by positivity))
  simp only [Model.drift, Pi.add_apply, Real.norm_eq_abs]
  have h1 := (abs_le.1 hfu).1
  have h2 : |M.f θ 0 (-K)| ≥ -M.f θ 0 (-K) := neg_le_abs _
  rw [abs_le]
  constructor <;> nlinarith [hH.1, hH.2]

end Q61h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q218

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The time-clamped effort `α'_r = I^h(θ; r ∧ T, Z_r)` started at `t` is progressive. -/
lemma alphac_prog (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (Z : ℝ≥0 → Ω → ℝ) (hZ : IsStronglyProgressive (S.filt t) Z) :
    IsStronglyProgressive (S.filt t)
      (startAt t (fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω))) := by
  classical
  intro s
  have heq : (fun p : Set.Iic s × Ω =>
      startAt t (fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω)) p.1 p.2) =
      fun p => if p ∈ {p : Set.Iic s × Ω | t ≤ (p.1 : ℝ≥0)} then
        M.Ih θ (Q61h.clampT M ((p.1 : ℝ≥0) : ℝ)) (Z p.1 p.2) else 0 := by
    funext p; by_cases hp : t ≤ (p.1 : ℝ≥0) <;> simp [startAt, hp]
  rw [heq]
  letI : MeasurableSpace Ω := S.filt t s
  have hcoe : Measurable (fun p : Set.Iic s × Ω => ((p.1 : ℝ≥0) : ℝ)) :=
    (measurable_subtype_coe.comp measurable_fst).coe_nnreal_real
  have hc : MeasurableSet {p : Set.Iic s × Ω | t ≤ (p.1 : ℝ≥0)} :=
    measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
  refine (Measurable.ite hc ?_ measurable_const).stronglyMeasurable
  exact (Q61h.Ih_meas M θ hM).comp (hcoe.prodMk (hZ s).measurable)

lemma alphac_bound (hM : M.A22) (r z : ℝ) :
    |M.Ih θ (Q61h.clampT M r) z| ≤ M.Λ₀ * |z| :=
  L25.Ih_bound M θ hM (Q61h.clampT_mem M r) z

lemma Lbar_eq_set {a : ℝ} (haT : a ≤ M.T) :
    M.Lbar θ a = ∫ r in Icc a M.T, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT, integral_Icc_eq_integral_Ioc]

/-- (2.18), "only if": an admissible contract for `(t, x)` forces `x ≤ L̄^θ_t`. -/
theorem le_Lbar (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (x : ℝ) (ht : t < M.T) (η Z : ℝ≥0 → Ω → ℝ) (hA : M.InA S θ t x η Z) :
    x ≤ M.Lbar θ t := by
  classical
  obtain ⟨J, ⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, hJc⟩, hfin⟩ := hA
  have hΛ := L34.Λ₀_pos M hM
  set α' : ℝ≥0 → Ω → ℝ := fun r ω => M.Ih θ (Q61h.clampT M r) (Z r ω) with hα'
  have hαp := alphac_prog M θ hM S t Z hZp
  -- square integrability of the clamped effort
  have hpt : ∀ r ω, ‖startAt t α' r ω‖ₑ ^ 2 ≤ ENNReal.ofReal (M.Λ₀ ^ 2) * ‖startAt t Z r ω‖ₑ ^ 2 := by
    intro r ω
    by_cases hr : t ≤ r
    · simp only [startAt, if_pos hr, hα', Real.enorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_pow hΛ.le, ← mul_pow, ← ENNReal.ofReal_mul hΛ.le]
      gcongr
      exact alphac_bound M θ hM _ _
    · simp [startAt, hr]
  have hL2 : L2F (S.filt t) S.P M.T (startAt t α') := by
    refine ⟨hαp, ?_⟩
    have hb : ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t α' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P ≤
        ENNReal.ofReal (M.Λ₀ ^ 2) *
          ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
      calc ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t α' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
          ≤ ∫⁻ ω, ENNReal.ofReal (M.Λ₀ ^ 2) *
              ∫⁻ s in Icc (0:ℝ) M.T, ‖startAt t Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P := by
            refine lintegral_mono fun ω => ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono fun r => hpt _ _
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    exact lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ.1.2)
  obtain ⟨I, hI⟩ := ito_exists_filt S t M.T (startAt t α') hL2
    (fun s hs ω => by simp [startAt, not_le.2 hs])
  set K : ℝ := max (max Kz 0) M.Λ₀ with hK
  have hZK : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, |α' r ω| ≤ K * |Z r ω| := fun r _ _ ω =>
    (alphac_bound M θ hM _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  obtain ⟨hQprob, hMint, hM0⟩ := girsanov_bmo_mean_zero S t M.T ht.le Z α' J I K hZK hαZ hJ hI
  -- the pathwise inequality
  have hpath : ∀ᵐ ω ∂S.P, x + (J M.T ω - J t ω -
      ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω) ≤ M.Lbar θ t := by
    filter_upwards [hfin, Conv.energy_ae_fin hJ.1] with ω ⟨hint, hfwd⟩ hE
    have hmem : ∀ r ∈ Icc (t : ℝ) M.T, r ∈ Icc (0:ℝ) M.T := fun r hr =>
      ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2⟩
    have htr : ∀ r ∈ Icc (t : ℝ) M.T, t ≤ r.toNNReal := fun r hr => by
      rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal hr.1
    have hrT : ∀ r ∈ Icc (t : ℝ) M.T, r.toNNReal ≤ M.T := fun r hr => by
      rw [← Real.toNNReal_coe (r := M.T)]; exact Real.toNNReal_le_toNNReal hr.2
    have hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (t : ℝ) M.T) :=
      (Conv.integrableOn_sq hJ.1.1 M.T (NNReal.coe_nonneg t) ω hE).congr_fun
        (fun r hr => by simp only [startAt, if_pos (htr r hr)]) measurableSet_Icc
    -- measurable versions of the paths
    have hzm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω :=
      Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => Z (min r.toNNReal M.T) ω)
        (Conv.prog_joint hZp M.T).measurable
    have hprod : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω *
        M.Ih θ (Q61h.clampT M ((min r.toNNReal M.T : ℝ≥0) : ℝ)) (Z (min r.toNNReal M.T) ω) :=
      hzm.mul ((Q61h.Ih_meas M θ hM).comp
        (((measurable_real_toNNReal.min measurable_const).coe_nnreal_real).prodMk hzm))
    have hZα : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * α' r.toNNReal ω) (Icc (t : ℝ) M.T) := by
      refine Integrable.mono' (hZ2.const_mul M.Λ₀) ?_ ?_
      · refine hprod.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
          (Eventually.of_forall fun r hr => ?_))
        simp only [hα', min_eq_left (hrT r hr)]
      · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
        have hb := alphac_bound M θ hM (r.toNNReal : ℝ) (Z r.toNNReal ω)
        simp only [hα', Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (Z r.toNNReal ω), sq_abs (Z r.toNNReal ω)]
    have hdiff : IntegrableOn (fun r => M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω)
        (Icc (t : ℝ) M.T) := hint.sub hZα
    have hle : ∫ r in Icc (t : ℝ) M.T, (M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω) ≤
        ∫ r in Icc (t : ℝ) M.T, M.f θ r M.C₀ := by
      refine setIntegral_mono_on hdiff (L34.intOn_fC₀ M θ hM (NNReal.coe_nonneg t) le_rfl)
        measurableSet_Icc fun r hr => ?_
      have hr0 := hmem r hr
      have hrr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr0.1
      have hηr := (hηb r.toNNReal (htr r hr) (hrT r hr) ω).2
      have hfm : M.f θ r (η r.toNNReal ω) ≤ M.f θ r M.C₀ :=
        (L34.f_strictMonoOn M hM θ hr0).monotoneOn hηr (mem_Iic.2 le_rfl) hηr
      have hh := hM.h_nonneg θ r hr0 (M.Ih θ r (Z r.toNNReal ω))
      simp only [Model.drift, Model.H, hα', hrr, Q61h.clampT_eq M hr0]
      linarith
    have hsplit : ∫ r in Icc (t : ℝ) M.T, M.drift θ η Z ω r =
        (∫ r in Icc (t : ℝ) M.T, (M.drift θ η Z ω r - Z r.toNNReal ω * α' r.toNNReal ω)) +
        ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω := by
      rw [← integral_add hdiff hZα]; congr 1; funext r; ring
    have hf := hfwd
    simp only [Model.fwd] at hf
    rw [Lbar_eq_set M θ (by exact_mod_cast ht.le)]
    linarith
  -- integrate under the Girsanov measure
  set Q := S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (I M.T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) M.T, (α' r.toNNReal ω) ^ 2)) with hQ
  have hQP : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  haveI := hQprob
  calc x = ∫ ω, (x + (J M.T ω - J t ω -
        ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α' r.toNNReal ω)) ∂Q := by
        rw [integral_add (integrable_const x) hMint, hM0, integral_const]
        simp
    _ ≤ ∫ _ω, M.Lbar θ t ∂Q :=
        integral_mono_ae ((integrable_const x).add hMint) (integrable_const _) (hQP.ae_le hpath)
    _ = M.Lbar θ t := by rw [integral_const]; simp

/-- (2.18): for `t < T`, `𝒜^θ_{t,x} ≠ ∅` if and only if `x ≤ L̄^θ_t`. -/
theorem eq218 (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0) (x : ℝ)
    (ht : t < M.T) : (∃ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z) ↔ x ≤ M.Lbar θ t := by
  constructor
  · rintro ⟨η, Z, h⟩; exact le_Lbar M θ hM S t x ht η Z h
  · intro hx
    obtain ⟨N, hN⟩ := (lemma_3_4 M hM S θ t ht 1 one_pos).1 x hx
    exact ⟨_, _, (hN N le_rfl).2.2.2.1⟩

end Q218
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q36b

theorem val_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0), t < M.T →
    ∀ v ∈ M.valSet0 S θ t,
      |v| ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t))) := by
  obtain ⟨C, hC, hb⟩ := Q36.reward_bound T C₀ Λ₀
  refine ⟨C, hC, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S θ t ht v hv
  obtain ⟨x, η, Z, J, I, hA, hR, hI, _, _, rfl⟩ := hv
  have := S.isProb
  -- `R_t ≤ x ≤ L̄_t`
  have hxR : M.R θ t ≤ x := by
    obtain ⟨ω, hω⟩ := hR.exists
    have h := hω t le_rfl ht.le
    simpa [Model.fwd] using h
  have hxL : x ≤ M.Lbar θ t := Q218.le_Lbar M θ hM S t x ht η Z ⟨J, hA⟩
  have hbd := hb M hT hC0 hΛ hM S θ t x ht hxL η Z ⟨J, hA⟩ I hI
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) Z) I
  set f : Ω → ℝ → ℝ := fun ω r => M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω
  have hG : ∀ ω, ENNReal.ofReal |∫ r in Icc (t : ℝ) M.T, f ω r| ≤
      ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r| := fun ω =>
    (ENNReal.ofReal_le_ofReal MeasureTheory.abs_integral_le_integral_abs).trans
      (Conv.ofReal_int_le (Eventually.of_forall fun _ => abs_nonneg _))
  have hmain : ENNReal.ofReal |∫ ω, (∫ r in Icc (t : ℝ) M.T, f ω r) ∂Q| ≤
      ENNReal.ofReal (C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) :=
    calc _ ≤ ENNReal.ofReal (∫ ω, |∫ r in Icc (t : ℝ) M.T, f ω r| ∂Q) :=
          ENNReal.ofReal_le_ofReal MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫⁻ ω, ENNReal.ofReal |∫ r in Icc (t : ℝ) M.T, f ω r| ∂Q :=
          Conv.ofReal_int_le (Eventually.of_forall fun _ => abs_nonneg _)
      _ ≤ ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r| ∂volume ∂Q := lintegral_mono hG
      _ ≤ _ := hbd
  have hmono : C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))) ≤
      C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t))) := by
    have ht' : (t : ℝ) < M.T := by exact_mod_cast ht
    gcongr
  have hfin := hmain.trans (ENNReal.ofReal_le_ofReal hmono)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin

/-- The bound for `V^P_0(θ; t) = sup valSet0`, which also covers an empty value set. -/
theorem V0P_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ), 0 ≤ t → t < M.T →
      |M.V0P S θ t| ≤ C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t))) := by
  obtain ⟨C, hC, hb⟩ := val_bound T C₀ Λ₀
  refine ⟨C, hC, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S θ t h0 ht
  have ht' : t.toNNReal < M.T := by
    rw [← Real.toNNReal_coe (r := M.T)]; exact (Real.toNNReal_lt_toNNReal_iff (lt_of_le_of_lt h0 ht)).2 ht
  have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ h0
  have hb' := hb M hT hC0 hΛ hM S θ t.toNNReal ht'
  rw [hcoe] at hb'
  set B := C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t)))
  have hB0 : 0 ≤ B := by positivity
  unfold Model.V0P
  rcases (M.valSet0 S θ t.toNNReal).eq_empty_or_nonempty with he | hne
  · rw [he, Real.sSup_empty, abs_zero]; exact hB0
  · have hbdd : BddAbove (M.valSet0 S θ t.toNNReal) :=
      ⟨B, fun v hv => (le_abs_self v).trans (hb' v hv)⟩
    rw [abs_le]
    obtain ⟨v, hv⟩ := hne
    constructor
    · have := neg_abs_le v
      have := hb' v hv
      have := le_csSup hbdd hv
      linarith
    · exact csSup_le ⟨v, hv⟩ fun w hw => (le_abs_self w).trans (hb' w hw)
end Q36b
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q36c

theorem u0bar_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    M.A27 → ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ), 0 ≤ t → t < M.T →
      |M.u0bar S t + M.cP t| ≤ C * Real.sqrt ((M.T : ℝ) - t) := by
  obtain ⟨C, hC, hb⟩ := Q36b.V0P_bound T C₀ Λ₀
  set K : ℝ := (T : ℝ) + 2 * max Λ₀ 0 + 1 with hK
  have hK0 : 0 < K := by have := T.2; have := le_max_right Λ₀ 0; rw [hK]; linarith
  refine ⟨C * Real.sqrt K, by positivity, ?_⟩
  intro Θ _ M hT hC0 hΛ hM h27 Ω _ S t h0 ht
  have hmem : t ∈ Icc (0:ℝ) M.T := ⟨h0, ht.le⟩
  set B := C * Real.sqrt K * Real.sqrt ((M.T : ℝ) - t) with hB
  have hB0 : 0 ≤ B := by positivity
  have hθ : ∀ θ : Θ, |M.V0P S θ t| ≤ B := by
    intro θ
    refine (hb M hT hC0 hΛ hM S θ t h0 ht).trans ?_
    have hL := R35.Lbar_le_zero M hM θ h0 ht.le
    have hR := (h27.R_bounds θ t hmem).1
    have hle : ((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t)) ≤
        ((M.T : ℝ) - t) * K := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have h1 : M.Λ₀ ≤ max Λ₀ 0 := by rw [hΛ]; exact le_max_left _ _
      have h2 : (M.T : ℝ) = T := by rw [hT]
      rw [hK]; linarith
    calc C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - M.R θ t + ((M.T : ℝ) - t - M.R θ t)))
        ≤ C * Real.sqrt (((M.T : ℝ) - t) * K) := by gcongr
      _ = B := by
        rw [hB, Real.sqrt_mul (by linarith)]; ring
  have heq : M.u0bar S t + M.cP t = ⨆ θ : Θ, M.V0P S θ t := by
    unfold Model.u0bar; ring
  rw [heq]
  rcases isEmpty_or_nonempty Θ with hE | hN
  · rw [Real.iSup_of_isEmpty, abs_zero]; exact hB0
  · have hbdd : BddAbove (Set.range fun θ : Θ => M.V0P S θ t) :=
      ⟨B, by rintro _ ⟨θ, rfl⟩; exact (le_abs_self _).trans (hθ θ)⟩
    rw [abs_le]
    obtain ⟨θ0⟩ := id hN
    constructor
    · have := le_ciSup hbdd θ0
      have := neg_abs_le (M.V0P S θ0 t)
      have := hθ θ0
      linarith
    · exact ciSup_le fun θ => (le_abs_self _).trans (hθ θ)
end Q36c
end DynPrincipalAgent.HJB



open MeasureTheory Set Real

namespace DynPrincipalAgent.HJB
namespace Ex76

theorem paths (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) :
    let x0 := -2 * exp (-C₀)
    let η : ℝ → ℝ := fun t => if t < 1 / 2 then C₀ else C₀ - log 3
    let X : ℝ → ℝ := fun s => x0 - ∫ r in (0:ℝ)..s, -exp (-(η r))
    let R0 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t)
    let R1 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t)
    let Lbar : ℝ → ℝ := fun t => ∫ _r in t..(1:ℝ), -exp (-C₀)
    let ηt : ℝ := -log (n + 4 * exp (-C₀))
    (∀ t ∈ Icc (0:ℝ) 1, R1 t ≤ R0 t ∧ R0 t ≤ Lbar t ∧ Lbar t = -exp (-C₀) * (1 - t)) ∧
    (∀ s ∈ Ico (0:ℝ) (1 / 2), R0 s - exp (-C₀) < X s) ∧
    X (1 / 2) = R0 (1 / 2) - exp (-C₀) ∧ X 1 = 0 ∧
    (x0 - n / 2) - (∫ _r in (1 / 2 : ℝ)..1, -exp (-ηt)) = 0 ∧
    ∫ _r in (1 / 2 : ℝ)..1, (0 - ηt) = (1 / 2) * log (n + 4 * exp (-C₀)) := by
  intro x0 η X R0 R1 Lbar ηt
  have he : 0 < exp (-C₀) := exp_pos _
  have h3 : exp (-(C₀ - log 3)) = 3 * exp (-C₀) := by
    rw [show -(C₀ - log 3) = log 3 + -C₀ by ring, exp_add, exp_log (by norm_num)]
  -- integral of η on [0, s] for s ≤ 1/2
  have hI1 : ∀ s, 0 ≤ s → s ≤ 1 / 2 → ∫ r in (0:ℝ)..s, -exp (-(η r)) = -exp (-C₀) * s := by
    intro s h0 hs
    rw [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => -exp (-C₀)) fun r hr => ?_]
    · rw [setIntegral_const, Real.volume_real_Ioo_of_le h0, smul_eq_mul]; ring
    · simp only [η, if_pos (lt_of_lt_of_le hr.2 hs)]
  have hI2 : ∫ r in (1/2:ℝ)..1, -exp (-(η r)) = -(3 * exp (-C₀)) * (1 / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ => -(3 * exp (-C₀))) fun r hr => ?_]
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
    · simp only [η, if_neg (not_lt.2 hr.1.le), h3]
  have hm : Measurable (fun r => -exp (-(η r))) := by
    have : Measurable η := Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact (Real.measurable_exp.comp this.neg).neg
  have hII : ∀ a b : ℝ, IntervalIntegrable (fun r => -exp (-(η r))) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := 3 * exp (-C₀)) (by simp)
      hm.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (exp_pos _)]
    by_cases hr : r < 1 / 2
    · simp only [η, if_pos hr]; linarith
    · simp only [η, if_neg hr, h3]; rfl
  have hpos : 0 < n + 4 * exp (-C₀) := by linarith
  have hηt : exp (-ηt) = n + 4 * exp (-C₀) := by
    simp only [ηt, neg_neg, exp_log hpos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hL : Lbar t = -exp (-C₀) * (1 - t) := by
      simp only [Lbar, intervalIntegral.integral_const, smul_eq_mul]; ring
    refine ⟨?_, ?_, hL⟩
    · by_cases h : t < 1 / 2
      · simp only [R1, R0, if_pos h, x0]; nlinarith [ht.1]
      · simp only [R1, R0, if_neg h, x0]; nlinarith [ht.2]
    · rw [hL]
      by_cases h : t < 1 / 2
      · simp only [R0, if_pos h, x0]; nlinarith
      · simp only [R0, if_neg h]; rfl
  · intro s hs
    have hX : X s = x0 + exp (-C₀) * s := by
      simp only [X, hI1 s hs.1 hs.2.le]; ring
    rw [hX]
    simp only [R0, if_pos hs.2, x0]
    nlinarith [hs.2]
  · have hX : X (1 / 2) = x0 + exp (-C₀) * (1 / 2) := by
      simp only [X, hI1 (1/2) (by norm_num) le_rfl]; ring
    rw [hX]
    simp only [R0, lt_irrefl, if_false, x0]; ring
  · simp only [X]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 (1/2)) (hII (1/2) 1),
      hI1 (1/2) (by norm_num) le_rfl, hI2]
    simp only [x0]; ring
  · rw [intervalIntegral.integral_const, smul_eq_mul, hηt]
    simp only [x0]; ring
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    simp only [ηt]; ring
end Ex76
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology Real
open scoped NNReal

namespace DynPrincipalAgent.HJB
namespace Q76b

/-- A continuous piecewise-affine function with a break at `1/2` is Lipschitz with constant
`|b| + |d|`. -/
lemma pl_lip {a b c d : ℝ} (hcont : a + b / 2 = c + d / 2) (s s' : ℝ) :
    |((if s < 1 / 2 then a + b * s else c + d * s) - (if s' < 1 / 2 then a + b * s' else c + d * s'))|
      ≤ (|b| + |d|) * |s - s'| := by
  have key : ∀ u v : ℝ, u < 1 / 2 → 1 / 2 ≤ v →
      |(a + b * u) - (c + d * v)| ≤ (|b| + |d|) * |u - v| := by
    intro u v hu hv
    have e : (a + b * u) - (c + d * v) = b * (u - 1 / 2) + d * (1 / 2 - v) := by linarith
    rw [e]
    have h1 : |u - 1 / 2| ≤ |u - v| := by
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    have h2 : |1 / 2 - v| ≤ |u - v| := by
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
    calc |b * (u - 1 / 2) + d * (1 / 2 - v)| ≤ |b * (u - 1 / 2)| + |d * (1 / 2 - v)| := abs_add_le _ _
      _ = |b| * |u - 1 / 2| + |d| * |1 / 2 - v| := by rw [abs_mul, abs_mul]
      _ ≤ |b| * |u - v| + |d| * |u - v| := by gcongr
      _ = _ := by ring
  have hb := abs_nonneg b
  have hd := abs_nonneg d
  have hss := abs_nonneg (s - s')
  split_ifs with h1 h2 h2
  · have : (a + b * s) - (a + b * s') = b * (s - s') := by ring
    rw [this, abs_mul]; nlinarith
  · exact key s s' h1 (not_lt.1 h2)
  · have := key s' s h2 (not_lt.1 h1)
    rw [abs_sub_comm, abs_sub_comm s s']; exact this
  · have : (c + d * s) - (c + d * s') = d * (s - s') := by ring
    rw [this, abs_mul]; nlinarith

lemma hd_f (η : ℝ) : HasDerivAt (fun η : ℝ => -exp (-η)) (exp (-η)) η := by
  exact (((hasDerivAt_neg η).exp).neg).congr_deriv (by ring)

lemma hd_f2 (η : ℝ) : HasDerivAt (fun η : ℝ => exp (-η)) (-exp (-η)) η := by
  simpa using (hasDerivAt_neg η).exp

lemma hd_h {k : ℝ} (hk : k ≠ 0) (α : ℝ) : HasDerivAt (fun α : ℝ => α ^ 2 / (2 * k)) (α / k) α := by
  have h : HasDerivAt (fun α : ℝ => α ^ 2 / (2 * k)) ((2 * α) / (2 * k)) α := by
    simpa using (hasDerivAt_pow 2 α).div_const (2 * k)
  convert h using 1; field_simp

lemma hd_h2 (k α : ℝ) : HasDerivAt (fun α : ℝ => α / k) (1 / k) α := by
  exact (hasDerivAt_id' α).div_const k

lemma deriv_f : deriv (fun η : ℝ => -exp (-η)) = fun η => exp (-η) := by
  funext η; exact (hd_f η).deriv

lemma deriv_f2 : deriv (fun η : ℝ => exp (-η)) = fun η => -exp (-η) := by
  funext η; exact (hd_f2 η).deriv

lemma deriv_h {k : ℝ} (hk : k ≠ 0) : deriv (fun α : ℝ => α ^ 2 / (2 * k)) = fun α => α / k := by
  funext α; exact (hd_h hk α).deriv

lemma deriv_h2 (k : ℝ) : deriv (fun α : ℝ => α / k) = fun _ => 1 / k := by
  funext α; exact (hd_h2 k α).deriv

/-- Example 7.6 satisfies the standing assumptions (Assumptions 2.2 and 3.1). -/
theorem standing (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀)
    (h1 : 0 < θ₁) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    ∃ Λ₀ Λ₁ K : ℝ, Model.Standing (Θ := Bool)
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 } := by
  intro x0 th R
  set e := exp (-C₀) with he
  have he0 : 0 < e := exp_pos _
  have he1 : e < 1 := by rw [he]; simpa using Real.exp_lt_exp.2 (show -C₀ < 0 by linarith)
  have heC : e * exp C₀ = 1 := by rw [he, ← exp_add]; simp
  have hth : ∀ b, 0 < th b := fun b => by cases b <;> simp [th, h0, h1]
  set Λ := exp C₀ + θ₀ + 1 / θ₀ + θ₁ + 1 / θ₁ + n + 2 with hΛdef
  have hθ₀' : 0 < 1 / θ₀ := by positivity
  have hθ₁' : 0 < 1 / θ₁ := by positivity
  have hexpC : 0 < exp C₀ := exp_pos _
  have hΛ : 0 < Λ := by positivity
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; linarith
  have hinvΛ : 1 / Λ ≤ e := by
    rw [div_le_iff₀ hΛ]
    have : exp C₀ ≤ Λ := by rw [hΛdef]; linarith
    nlinarith
  have hthΛ : ∀ b, th b ≤ Λ ∧ 1 / th b ≤ Λ := by
    intro b; cases b
    · simp only [th, Bool.false_eq_true, if_false]; constructor <;> (rw [hΛdef]; linarith)
    · simp only [th, if_true]; constructor <;> (rw [hΛdef]; linarith)
  set K := 2 * n + 4 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  -- Lipschitz bound of `R`
  have hRlip : ∀ b s s', |R b s - R b s'| ≤ K * |s - s'| := by
    intro b s s'
    cases b
    · have h := pl_lip (a := x0) (b := 3 * e) (c := -e) (d := e)
        (by simp only [x0]; rw [← he]; ring) s s'
      have e1 : ∀ t, (if t < 1 / 2 then x0 + 3 * e * t else -e * (1 - t)) =
          (if t < 1 / 2 then x0 + 3 * e * t else -e + e * t) := fun t => by
        split_ifs <;> ring
      simp only [R, Bool.false_eq_true, if_false]
      rw [← he, e1 s, e1 s']
      refine h.trans ?_
      rw [abs_of_pos (by positivity), abs_of_pos he0]
      gcongr; rw [hK]; linarith
    · have h := pl_lip (a := x0) (b := -n) (c := 2 * (x0 - n / 2)) (d := -(2 * (x0 - n / 2)))
        (by ring) s s'
      have e1 : ∀ t, (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t)) =
          (if t < 1 / 2 then x0 + -n * t else 2 * (x0 - n / 2) + -(2 * (x0 - n / 2)) * t) :=
        fun t => by split_ifs <;> ring
      simp only [R, if_true]
      rw [e1 s, e1 s']
      refine h.trans ?_
      have hx0 : x0 = -2 * e := rfl
      rw [abs_neg, abs_neg, abs_of_pos (by linarith),
        abs_of_neg (by rw [hx0]; nlinarith)]
      gcongr
      rw [hK, hx0]; nlinarith
  -- bounds of `R`
  have hRlow : ∀ b, ∀ s ∈ Icc (0:ℝ) 1, -Λ ≤ R b s := by
    intro b s hs
    have hx0 : x0 = -2 * e := rfl
    have hΛn : n + 2 ≤ Λ := by rw [hΛdef]; linarith
    cases b
    · simp only [R, Bool.false_eq_true, if_false]
      rw [← he]
      split_ifs
      · rw [hx0]; nlinarith [hs.1]
      · nlinarith [hs.2]
    · simp only [R, if_true]
      split_ifs with hlt
      · rw [hx0]; nlinarith [hs.1]
      · rw [hx0]; nlinarith [hs.2, hs.1]
  have hpaths := Ex76.paths C₀ hC n hn
  simp only at hpaths
  obtain ⟨hp1, -⟩ := hpaths
  refine ⟨Λ, K, K, ?_⟩
  have hmod : IsModulus (fun δ => K * δ) := by
    refine ⟨fun a _ b _ hab => by nlinarith, ?_, fun δ hδ => by nlinarith⟩
    have : Tendsto (fun δ : ℝ => K * δ) (𝓝 0) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hρ0 : ∀ δ : ℝ, 0 ≤ K * |δ| := fun δ => by positivity
  have h27 : Model.A27 (Θ := Bool)
      { T := 1, C₀ := C₀, Λ₀ := Λ, Λ₁ := K, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 } := by
    refine ⟨fun b s hs => ⟨hRlow b s hs, ?_⟩, fun b => ?_, fun b s _ s' _ => hRlip b s s'⟩
    · have hs' : s ∈ Icc (0:ℝ) 1 := by simpa using hs
      obtain ⟨hR10, hR0L, hL⟩ := hp1 s hs'
      have hLbar : Model.Lbar (Θ := Bool)
          { T := 1, C₀ := C₀, Λ₀ := Λ, Λ₁ := K, ρ := fun δ => K * δ,
            f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
            c := fun _ _ => exp (-C₀), cP := fun _ => 0 } b s = ∫ _r in s..(1:ℝ), -exp (-C₀) := by
        simp [Model.Lbar]
      rw [hLbar]
      cases b
      · exact hR0L
      · exact hR10.trans hR0L
    · cases b
      · simp [R]; norm_num
      · simp [R]; norm_num
  refine ⟨?_, ?_⟩
  · refine
      { T_pos := by simp
        C₀_pos := hC
        Λ₀_ge_one := hΛ1
        modulus := hmod
        f_diff := fun b s _ => ?_
        f_le := fun b s _ η hη => ?_
        f_deriv_ge := fun b s _ η hη => ?_
        f_deriv2_le := fun b s _ η hη => ?_
        f_C₀_ge := fun b s _ => ?_
        h_diff := fun b s _ => ?_
        h_nonneg := fun b s _ α => ?_
        h_zero := fun b s _ => ?_
        h_deriv2 := fun b s _ α => ?_
        f_unif := fun b s _ s' _ η _ => ?_
        h_unif := fun b s _ s' _ α => ?_
        dh_unif := fun b s _ s' _ α => ?_
        f_meas := ?_
        h_meas := ?_
        dh_meas := ?_ }
    · simp only
      rw [deriv_f]
      exact ⟨fun η => (hd_f η).differentiableAt, fun η => (hd_f2 η).differentiableAt⟩
    · simp only
      have : e ≤ exp (-η) := exp_le_exp.2 (by linarith)
      have : -1 / Λ = -(1 / Λ) := by ring
      linarith
    · simp only; rw [deriv_f]
      have : e ≤ exp (-η) := exp_le_exp.2 (by linarith)
      linarith
    · simp only; rw [deriv_f, deriv_f2]
      have : e ≤ exp (-η) := exp_le_exp.2 (by linarith)
      have : -1 / Λ = -(1 / Λ) := by ring
      linarith
    · simp only; rw [← he]; linarith
    · simp only
      rw [deriv_h (hth b).ne']
      exact ⟨fun α => (hd_h (hth b).ne' α).differentiableAt, fun α => (hd_h2 _ α).differentiableAt⟩
    · simp only; have := hth b; positivity
    · simp only; simp
    · simp only
      rw [deriv_h (hth b).ne', deriv_h2]
      obtain ⟨hA, hB⟩ := hthΛ b
      constructor
      · rw [div_le_div_iff₀ hΛ (hth b)]; linarith
      · exact hB
    · simp only [sub_self, abs_zero]; exact hρ0 _
    · simp only [sub_self, abs_zero]; exact hρ0 _
    · simp only [sub_self, abs_zero]; exact hρ0 _
    · simp only
      exact (continuous_exp.comp continuous_neg).neg.measurable.comp (measurable_snd.comp measurable_snd)
    · simp only
      have hthm : Measurable th := measurable_of_countable _
      exact ((measurable_snd.comp measurable_snd).pow_const 2).div
        (measurable_const.mul (hthm.comp measurable_fst))
    · simp only
      have hthm : Measurable th := measurable_of_countable _
      have : (fun p : Bool × ℝ × ℝ => deriv (fun α => α ^ 2 / (2 * th p.1)) p.2.2) =
          fun p => p.2.2 / th p.1 := by
        funext p; rw [deriv_h (hth p.1).ne']
      rw [this]
      exact (measurable_snd.comp measurable_snd).div (hthm.comp measurable_fst)
  · refine
      { a27 := h27
        c_ge := fun b t _ => by simp only; first | exact hinvΛ | (rw [← he]; exact hinvΛ)
        cP_nonneg := fun t _ => le_rfl
        c_unif := fun b t _ s _ => by simp only [sub_self, abs_zero]; exact hρ0 _
        cP_unif := fun t _ s _ => by simp only [sub_self, abs_zero]; exact hρ0 _
        c_bdd := fun b t _ => by
          simp only; rw [abs_of_pos (exp_pos _)]; linarith
        cP_bdd := fun t _ => by simp only [abs_zero]; linarith
        Λ₁_pos := by linarith
        Lund_lip := fun b t _ s _ => by
          simp only [Model.Lund]
          have := hRlip b t s
          simpa using this }

end Q76b
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology Real
open scoped NNReal

namespace DynPrincipalAgent.HJB
namespace Q76c

lemma deriv_h' {k : ℝ} (hk : k ≠ 0) : deriv (fun α : ℝ => α ^ 2 / (2 * k)) = fun α => α / k := by
  funext α
  have h : HasDerivAt (fun α : ℝ => α ^ 2 / (2 * k)) ((2 * α) / (2 * k)) α := by
    simpa using (hasDerivAt_pow 2 α).div_const (2 * k)
  rw [h.deriv]; field_simp

/-- Example 7.6: the closed forms `I^h(θ; t, z) = θ z`, `H(θ; t, z) = θ z² / 2`, and
`I^f(θ; t, y) = −ln(−y)` for `y ≤ f(θ; t, C₀) = −e^{−C₀}`. -/
theorem closed_forms (C₀ Λ₀ Λ₁ : ℝ) (ρ : ℝ → ℝ) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (R c : Bool → ℝ → ℝ) (cP : ℝ → ℝ) :
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let M : Model Bool :=
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := ρ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := c, cP := cP }
    ∀ (b : Bool) (t : ℝ),
      (∀ z : ℝ, M.Ih b t z = th b * z) ∧
      (∀ z : ℝ, M.H b t z = th b * z ^ 2 / 2) ∧
      (∀ y : ℝ, y ≤ -exp (-C₀) → M.If b t y = -log (-y)) := by
  intro th M b t
  have hth : 0 < th b := by cases b <;> simp [th, h0, h1]
  have hIh : ∀ z : ℝ, M.Ih b t z = th b * z := by
    intro z
    have hd : deriv (M.h b t) = fun α => α / th b := deriv_h' hth.ne'
    have hex : ∃ a, deriv (M.h b t) a = z := ⟨th b * z, by rw [hd]; field_simp⟩
    have key := Function.invFun_eq hex
    unfold Model.Ih
    rw [hd] at key ⊢
    simp only at key
    field_simp at key
    linarith
  refine ⟨hIh, fun z => ?_, fun y hy => ?_⟩
  · unfold Model.H
    rw [hIh]
    show z * (th b * z) - (th b * z) ^ 2 / (2 * th b) = th b * z ^ 2 / 2
    field_simp; ring
  · have hy0 : 0 < -y := lt_of_lt_of_le (exp_pos _) (by linarith)
    have hmem : -log (-y) ∈ Iic C₀ := by
      rw [mem_Iic, neg_le]
      have : exp (-C₀) ≤ -y := by linarith
      calc -C₀ = log (exp (-C₀)) := (log_exp _).symm
        _ ≤ log (-y) := log_le_log (exp_pos _) this
    have hex : ∃ a : Iic M.C₀, (fun η : Iic M.C₀ => M.f b t η) a = y := by
      refine ⟨⟨-log (-y), hmem⟩, ?_⟩
      show -exp (-(-log (-y))) = y
      rw [neg_neg, exp_log hy0]; ring
    have key := Function.invFun_eq hex
    unfold Model.If
    set w := (@Function.invFun (Iic M.C₀) ℝ ⟨⟨M.C₀, mem_Iic.mpr le_rfl⟩⟩ (fun η => M.f b t η) y)
      with hw
    have key' : -exp (-(w : ℝ)) = y := key
    have hexp : exp (-(w : ℝ)) = -y := by linarith
    have := congrArg log hexp
    rw [log_exp] at this
    linarith

end Q76c
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q76d

section Stoch
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma prog_det (𝓕 : Filtration ℝ≥0 mΩ) (g : ℝ → ℝ) (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => g s) := by
  intro i
  exact ((hg.comp (measurable_coe_nnreal_real.comp measurable_subtype_coe)).comp
    measurable_fst).stronglyMeasurable

/-- The zero simple integrand on `[0, T]`. -/
noncomputable def zeroSI (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    SimpleIntegrand 𝓕 P T where
  r := 1
  t := ![0, T]
  mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  start := by simp
  finish := by simp
  ξ := fun _ _ => 0
  meas := fun _ => stronglyMeasurable_const
  sq := fun _ => by simp

lemma isItoIntegral_zero (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) : IsItoIntegral 𝓕 P T W (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨isStronglyProgressive_const 𝓕 (0:ℝ), by simp⟩, stronglyAdapted_const 𝓕 (0:ℝ),
    fun _ => zeroSI 𝓕 P T, ?_, ?_⟩
  · simp [SimpleIntegrand.eval, zeroSI]
  · intro u _
    simp [SimpleIntegrand.integral, zeroSI]

lemma startAt_zero (t : ℝ≥0) : startAt t (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) = fun _ _ => 0 := by
  funext s ω; simp [startAt]

end Stoch

/-- Example 7.6: the deterministic contract `η = C₀ 1_{[0,1/2)} + (C₀ − ln 3) 1_{[1/2,1]}`, `Z = 0` is
admissible for the agent `θ₀` at `(0, x₀)`, and the agent quits at `τ = 1/2`. -/
theorem admissible (C₀ Λ₀ Λ₁ : ℝ) (ρ : ℝ → ℝ) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (hC : 0 < C₀) (n : ℝ) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let M : Model Bool :=
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := ρ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    let η : ℝ≥0 → Ω → ℝ := fun s _ => if (s : ℝ) < 1 / 2 then C₀ else C₀ - log 3
    M.InAWith S false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) ∧
      ∀ ω, M.hitTime false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) ω = (1 / 2 : ℝ≥0) := by
  intro x0 th R M η
  set ηR : ℝ → ℝ := fun r => if r < 1 / 2 then C₀ else C₀ - log 3 with hηR
  have hcf := Q76c.closed_forms C₀ Λ₀ Λ₁ ρ θ₀ θ₁ h0 h1 R (fun _ _ => exp (-C₀)) (fun _ => 0)
  have hH0 : ∀ r, M.H false r 0 = 0 := fun r => by
    have := (hcf false r).2.1 0
    rw [this]; ring
  have hlog3 : 0 < log 3 := log_pos (by norm_num)
  have hηm : Measurable ηR := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hdrift : ∀ ω (r : ℝ), 0 ≤ r →
      M.drift false η (fun _ _ => 0) ω r = -exp (-(ηR r)) := by
    intro ω r hr
    unfold Model.drift
    rw [hH0, add_zero]
    show -exp (-(if ((r.toNNReal : ℝ≥0) : ℝ) < 1 / 2 then C₀ else C₀ - log 3)) = _
    rw [Real.coe_toNNReal r hr]
  have hfwd : ∀ ω (s : ℝ≥0), M.fwd false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) s ω =
      x0 - ∫ r in (0:ℝ)..s, -exp (-(ηR r)) := by
    intro ω s
    unfold Model.fwd
    rw [sub_self, add_zero, intervalIntegral.integral_of_le (NNReal.coe_nonneg s), ← integral_Icc_eq_integral_Ioc]
    congr 1
    simp only [NNReal.coe_zero]
    exact setIntegral_congr_fun measurableSet_Icc fun r hr => hdrift ω r hr.1
  have hpaths := Ex76.paths C₀ hC 1 le_rfl
  obtain ⟨-, hp2, hp3, hp4, -⟩ := hpaths
  have hLund : ∀ s : ℝ, M.Lund false s =
      (if s < 1 / 2 then x0 + 3 * exp (-C₀) * s else -exp (-C₀) * (1 - s)) - exp (-C₀) := fun s => rfl
  have hT : ((M.T : ℝ≥0) : ℝ) = 1 := by simp [M]
  refine ⟨⟨?_, ?_, ?_, Eventually.of_forall fun ω => ⟨?_, ?_⟩⟩, fun ω => ?_⟩
  · -- `η ∈ 𝒜^P_0`
    refine ⟨prog_det _ ηR hηm, |C₀| + log 3, fun s _ _ ω => ?_⟩
    show -(|C₀| + log 3) ≤ ηR s ∧ ηR s ≤ C₀
    have := neg_abs_le C₀
    by_cases hs : (s : ℝ) < 1 / 2
    · simp only [hηR, if_pos hs]; constructor <;> linarith
    · simp only [hηR, if_neg hs]; constructor <;> linarith
  · -- `Z = 0 ∈ 𝒜^A_0`
    refine ⟨isStronglyProgressive_const _ (0:ℝ), 0, ?_⟩
    intro s _ _ A _
    simp
  · refine ⟨?_, Eventually.of_forall fun ω => continuousOn_const⟩
    rw [startAt_zero]
    exact isItoIntegral_zero _ _ _ _
  · -- integrable drift
    rw [hT]
    have hm : Measurable (fun r => -exp (-(ηR r))) := (Real.measurable_exp.comp hηm.neg).neg
    have hint : IntegrableOn (fun r => -exp (-(ηR r))) (Icc ((0:ℝ≥0):ℝ) 1) := by
      refine Measure.integrableOn_of_bounded (M := exp (-(C₀ - log 3))) (by simp)
        hm.aestronglyMeasurable (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (exp_pos _)]
      apply exp_le_exp.2
      by_cases hr : r < 1 / 2
      · simp only [hηR, if_pos hr]; linarith
      · simp only [hηR, if_neg hr]; rfl
    refine hint.congr_fun (fun r hr => (hdrift ω r (by simpa using hr.1)).symm) measurableSet_Icc
  · -- terminal condition
    rw [hfwd, hT]
    exact hp4
  · -- quitting time
    have hu : ∀ s : ℝ≥0, s ≤ 1 →
        M.fwd false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) s ω - M.Lund false s =
          (x0 - ∫ r in (0:ℝ)..s, -exp (-(ηR r))) -
            ((if (s : ℝ) < 1 / 2 then x0 + 3 * exp (-C₀) * s else -exp (-C₀) * (1 - s)) -
              exp (-C₀)) := fun s _ => by rw [hfwd, hLund]
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    have hhalf1 : (1 / 2 : ℝ≥0) ≤ M.T := by
      rw [← NNReal.coe_le_coe, hhalf, hT]; norm_num
    unfold Model.hitTime
    apply le_antisymm
    · refine hittingBtwn_le_of_mem zero_le hhalf1 ?_
      rw [mem_Iic, hu _ (by rw [← NNReal.coe_le_coe, hhalf]; norm_num), hhalf]
      have := hp3
      linarith
    · rw [hittingBtwn_def]
      simp only
      split_ifs with hex
      · refine le_csInf ?_ fun b hb => ?_
        · obtain ⟨j, hj, hjs⟩ := hex
          exact ⟨j, hj, hjs⟩
        · by_contra hlt
          push Not at hlt
          have hb1 : (b : ℝ) < 1 / 2 := by
            rw [← hhalf]; exact_mod_cast hlt
          have hbT : b ≤ 1 := by
            have := hb.1.2
            rw [← NNReal.coe_le_coe, hT] at this
            exact_mod_cast this
          have hmem := hb.2
          simp only [Set.mem_ofPred_eq, mem_Iic] at hmem
          rw [hu b hbT] at hmem
          have := hp2 b ⟨b.2, hb1⟩
          linarith
      · exact hhalf1

end Q76d
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q76e

/-- Example 7.6: the constant contract `η̃ ≡ −ln(n + 4e^{−C₀})`, `Z = 0` offered to the agent `θ₁` at
time `1/2` keeps him exactly at his reservation and gives the principal `½ ln(n + 4e^{−C₀})`; hence
`V^P_0(θ₁; 1/2) ≥ ½ ln(n + 4e^{−C₀})`. -/
theorem v0p_lower (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀)
    (h1 : 0 < θ₁) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let Mk : ℝ → ℝ → ℝ → Model Bool := fun Λ₀ Λ₁ K =>
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    ∃ Λ₀ Λ₁ K : ℝ, (Mk Λ₀ Λ₁ K).Standing ∧
      (1 / 2) * log (n + 4 * exp (-C₀)) ≤ (Mk Λ₀ Λ₁ K).V0P S true (1 / 2) := by
  intro x0 th R Mk
  obtain ⟨Λ, Λ1, K, hst⟩ := Q76b.standing C₀ hC n hn θ₀ θ₁ h0 h1
  refine ⟨Λ, Λ1, K, hst, ?_⟩
  set M := Mk Λ Λ1 K with hMdef
  have := S.isProb
  have hcf := Q76c.closed_forms C₀ Λ Λ1 (fun δ => K * δ) θ₀ θ₁ h0 h1 R (fun _ _ => exp (-C₀))
    (fun _ => 0)
  have hIh0 : ∀ r, M.Ih true r 0 = 0 := fun r => by
    have := (hcf true r).1 0
    rw [this]; ring
  have hH0 : ∀ r, M.H true r 0 = 0 := fun r => by
    have := (hcf true r).2.1 0
    rw [this]; ring
  set e := exp (-C₀) with he
  have he0 : 0 < e := exp_pos _
  set m := n + 4 * e with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  set ηt : ℝ := -log m with hηt
  have hfη : -exp (-ηt) = -m := by rw [hηt, neg_neg, exp_log hm0]
  have hηC : ηt ≤ C₀ := by
    rw [hηt, neg_le]
    have hle : e ≤ m := by rw [hm]; linarith
    calc -C₀ = log e := by rw [he, log_exp]
      _ ≤ log m := log_le_log he0 hle
  set t : ℝ≥0 := 1 / 2 with ht
  have htR : (t : ℝ) = 1 / 2 := by rw [ht]; norm_num
  have hT : ((M.T : ℝ≥0) : ℝ) = 1 := by simp [M, Mk]
  have htT : t < M.T := by
    rw [← NNReal.coe_lt_coe, htR, hT]; norm_num
  set η : ℝ≥0 → Ω → ℝ := fun _ _ => ηt with hη
  set Z : ℝ≥0 → Ω → ℝ := fun _ _ => 0 with hZ
  set x : ℝ := x0 - n / 2 with hx
  -- drift and forward process
  have hdrift : ∀ ω r, M.drift true η Z ω r = -m := fun ω r => by
    unfold Model.drift
    show -exp (-ηt) + M.H true r 0 = -m
    rw [hH0, add_zero, hfη]
  have hfwd : ∀ ω (s : ℝ≥0), t ≤ s →
      M.fwd true t x η Z Z s ω = x + m * ((s : ℝ) - 1 / 2) := by
    intro ω s hs
    have hs' : (1 / 2 : ℝ) ≤ s := by rw [← htR]; exact_mod_cast hs
    unfold Model.fwd
    rw [setIntegral_congr_fun measurableSet_Icc (fun r _ => hdrift ω r), setIntegral_const,
      htR, Real.volume_real_Icc_of_le hs', smul_eq_mul]
    simp only [hZ, sub_self, add_zero]
    ring
  have hx0 : x0 = -2 * e := rfl
  -- the reservation constraint holds with equality
  have hRfwd : ∀ ω (s : ℝ≥0), t ≤ s → s ≤ M.T → M.R true s ≤ M.fwd true t x η Z Z s ω := by
    intro ω s hs _
    have hs' : (1 / 2 : ℝ) ≤ s := by rw [← htR]; exact_mod_cast hs
    rw [hfwd ω s hs]
    show (if (s : ℝ) < 1 / 2 then x0 - n * s else 2 * (x0 - n / 2) * (1 - s)) ≤ _
    rw [if_neg (not_lt.2 hs'), hx, hm, hx0]
    nlinarith
  -- admissibility
  have hA : M.InAWith S true t x η Z Z := by
    refine ⟨⟨isStronglyProgressive_const _ ηt, |ηt|, fun s _ _ ω => ⟨neg_abs_le _, hηC⟩⟩,
      ⟨isStronglyProgressive_const _ (0:ℝ), 0, fun s _ _ A _ => by simp [hZ]⟩, ⟨?_,
        Eventually.of_forall fun ω => continuousOn_const⟩, Eventually.of_forall fun ω => ⟨?_, ?_⟩⟩
    · rw [Q76d.startAt_zero]; exact Q76d.isItoIntegral_zero _ _ _ _
    · exact (integrableOn_const (by simp)).congr_fun (fun r _ => (hdrift ω r).symm)
        measurableSet_Icc
    · rw [hfwd ω M.T htT.le, hT, hx, hm, hx0]; ring
  -- the effort and the Girsanov measure
  have halpha : startAt t (M.alpha (fun _ _ => true) Z) = fun _ _ => 0 := by
    funext s ω
    simp only [startAt, Model.alpha, hZ, hIh0]
    split_ifs <;> rfl
  have hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => true) Z))
      (fun _ _ => 0) := by
    rw [halpha]; exact Q76d.isItoIntegral_zero _ _ _ _
  have hQ : M.girsanov S t (M.alpha (fun _ _ => true) Z) (fun _ _ => 0) = S.P := by
    unfold Model.girsanov
    conv_rhs => rw [← withDensity_one (μ := S.P)]
    congr 1
    funext ω
    simp only [Model.alpha, hZ, hIh0]
    simp
  have hval : ∀ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih true r (Z r.toNNReal ω) - η r.toNNReal ω)) =
      1 / 2 * log m := by
    intro ω
    simp only [hZ, hη, hIh0, zero_sub]
    rw [setIntegral_const, htR, hT, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, hηt]
    ring
  have hmem : 1 / 2 * log m ∈ M.valSet0 S true t := by
    refine ⟨x, η, Z, Z, fun _ _ => 0, hA, Eventually.of_forall fun ω => hRfwd ω, hI,
      Eventually.of_forall fun ω => ?_, ?_, ?_⟩
    · simp only [hZ, hη, hIh0]
      exact integrableOn_const measure_Icc_lt_top.ne
    · rw [hQ]
      simp only [hval]
      exact integrable_const _
    · rw [hQ]
      simp only [hval, integral_const, probReal_univ, smul_eq_mul, one_mul]
  -- the value set is bounded above
  obtain ⟨C, _, hb⟩ := Q36b.val_bound 1 C₀ Λ
  have hbdd : BddAbove (M.valSet0 S true t) := by
    refine ⟨C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar true t - M.R true t + ((M.T : ℝ) - t -
      M.R true t))), fun v hv => (le_abs_self v).trans ?_⟩
    exact hb M rfl rfl rfl hst.a22 S true t htT v hv
  have ht2 : (1 / 2 : ℝ).toNNReal = t := by
    rw [ht]; ext; simp
  show 1 / 2 * log m ≤ sSup (M.valSet0 S true (1 / 2 : ℝ).toNNReal)
  rw [ht2]
  exact le_csSup hbdd hmem

end Q76e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q76f

theorem val_le (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C1 : ℝ, 0 < C1 ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (g : ℝ → ℝ) (D : ℝ), 0 ≤ D →
      (∀ s : ℝ, 0 ≤ s → s < M.T → g s ≤ D * Real.sqrt ((M.T : ℝ) - s)) →
      ∀ (θ : Θ) (t' : ℝ≥0) (x : ℝ), t' < M.T → x ≤ M.Lbar θ t' →
      ∀ v ∈ M.valSetWith S g θ t' x, v ≤ Real.sqrt ((M.T : ℝ) - t') *
        (C1 * Real.sqrt (M.Lbar θ t' - x + ((M.T : ℝ) - t' - x)) + D) := by
  obtain ⟨C1, hC1, hb1⟩ := Q36.reward_bound T C₀ Λ₀
  refine ⟨C1, hC1, ?_⟩
  intro Θ _ M hT hC0 hΛ hM Ω _ S g D hD hg θ t' x ht' hx
  set t : ℝ := (t' : ℝ) with htdef
  have hcoe : ((t' : ℝ≥0) : ℝ) = t := rfl
  have ht : t < M.T := by exact_mod_cast ht'
  set B : ℝ := Real.sqrt ((M.T : ℝ) - t) *
    (C1 * Real.sqrt (M.Lbar θ t - x + ((M.T : ℝ) - t - x)) + D) with hB
  have hB0 : 0 ≤ B := by positivity
  rintro v ⟨η, Z, J, I, hA, hI, hint, hInt, rfl⟩
  have := S.isProb
  have hx' : x ≤ M.Lbar θ t' := by rw [hcoe]; exact hx
  have hbd := hb1 M hT hC0 hΛ hM S θ t' x ht' hx' η Z ⟨J, hA⟩ I hI
  try rw [hcoe] at hbd
  -- the Girsanov measure is a probability measure
  obtain ⟨⟨hηp, Kη, hηb⟩, ⟨hZp, Kz, hZb⟩, ⟨hJ, _⟩, _⟩ := hA
  set K' : ℝ := max (max Kz 0) M.Λ₀ with hK'
  have hZK : ∀ s : ℝ≥0, t' ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t' s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K' * S.P A := fun s h1 h2 A hA' =>
    (hZb s h1 h2 A hA').trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  have hαZ : ∀ r : ℝ≥0, t' ≤ r → r ≤ M.T → ∀ ω,
      |M.alpha (fun _ _ => θ) Z r ω| ≤ K' * |Z r ω| := fun r _ hr ω =>
    (L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hQprob : IsProbabilityMeasure (M.girsanov S t' (M.alpha (fun _ _ => θ) Z) I) :=
    (girsanov_bmo_mean_zero S t' M.T ht'.le Z _ J I K' hZK hαZ hJ hI).1
  set Q := M.girsanov S t' (M.alpha (fun _ _ => θ) Z) I
  set τ : Ω → ℝ≥0 := M.hitTime θ t' x η Z J with hτ
  set f : Ω → ℝ → ℝ := fun ω r => M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω with hf
  set F : Ω → ℝ := fun ω => (∫ r in Icc (t' : ℝ) (τ ω), f ω r) +
    (if τ ω < M.T then g (τ ω) else 0) with hF
  set B2 : ℝ := D * Real.sqrt ((M.T : ℝ) - t) with hB2
  -- pointwise bound
  have hpt : ∀ᵐ ω ∂S.P, F ω ≤ (∫ r in Icc (t : ℝ) M.T, |f ω r|) + B2 := by
    filter_upwards [hint] with ω hω
    have hτT : τ ω ≤ M.T := hittingBtwn_le ω
    have htτ : t' ≤ τ ω := le_hittingBtwn ht'.le ω
    have h1 : ∫ r in Icc (t' : ℝ) (τ ω), f ω r ≤ ∫ r in Icc (t : ℝ) M.T, |f ω r| := by
      rw [← hcoe]
      refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
      refine setIntegral_mono_set hω.abs (Eventually.of_forall fun _ => abs_nonneg _) ?_
      exact Eventually.of_forall (Icc_subset_Icc le_rfl (by exact_mod_cast hτT))
    have h2 : (if τ ω < M.T then g (τ ω) else 0) ≤ B2 := by
      split_ifs with hlt
      · have hτ0 : (0:ℝ) ≤ τ ω := (τ ω).2
        have hτlt : ((τ ω : ℝ≥0) : ℝ) < M.T := by exact_mod_cast hlt
        have htτ' : t ≤ ((τ ω : ℝ≥0) : ℝ) := by rw [← hcoe]; exact_mod_cast htτ
        have hs : Real.sqrt ((M.T : ℝ) - (τ ω)) ≤ Real.sqrt ((M.T : ℝ) - t) :=
          Real.sqrt_le_sqrt (by linarith)
        calc g (τ ω) ≤ D * Real.sqrt ((M.T : ℝ) - (τ ω)) := hg _ hτ0 hτlt
          _ ≤ B2 := by rw [hB2]; gcongr
      · rw [hB2]; positivity
    simp only [hF]
    linarith
  -- integrate
  have hv : ∫ ω, F ω ∂Q ≤ ∫ ω, max (F ω) 0 ∂Q :=
    integral_mono hInt hInt.pos_part fun ω => le_max_left _ _
  have hQP : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  have hfin : ENNReal.ofReal (∫ ω, F ω ∂Q) ≤ ENNReal.ofReal B := by
    calc ENNReal.ofReal (∫ ω, F ω ∂Q) ≤ ENNReal.ofReal (∫ ω, max (F ω) 0 ∂Q) :=
          ENNReal.ofReal_le_ofReal hv
      _ ≤ ∫⁻ ω, ENNReal.ofReal (max (F ω) 0) ∂Q :=
          Conv.ofReal_int_le (Eventually.of_forall fun _ => le_max_right _ _)
      _ ≤ ∫⁻ ω, (∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r|) + ENNReal.ofReal B2 ∂Q := by
          refine lintegral_mono_ae ?_
          filter_upwards [hQP.ae_le hpt, hQP.ae_le hint] with ω hω hiω
          try rw [← hcoe] at hiω
          have hab : 0 ≤ ∫ r in Icc (t : ℝ) M.T, |f ω r| :=
            setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
          have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
          calc ENNReal.ofReal (max (F ω) 0)
              ≤ ENNReal.ofReal ((∫ r in Icc (t : ℝ) M.T, |f ω r|) + B2) :=
                ENNReal.ofReal_le_ofReal (max_le hω (by linarith))
            _ = ENNReal.ofReal (∫ r in Icc (t : ℝ) M.T, |f ω r|) + ENNReal.ofReal B2 :=
                ENNReal.ofReal_add hab hB20
            _ ≤ _ := by
                gcongr
                exact Conv.ofReal_int_le (Eventually.of_forall fun _ => abs_nonneg _)
      _ = (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |f ω r| ∂volume ∂Q) + ENNReal.ofReal B2 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (C1 * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x + ((M.T : ℝ) - t - x))))
            + ENNReal.ofReal B2 := by gcongr
      _ ≤ ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_add (by positivity) (by rw [hB2]; positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.sqrt_mul (by linarith), hB, hB2]
          ring_nf; rfl
  exact (ENNReal.ofReal_le_ofReal_iff hB0).1 hfin

end Q76f
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q76g

/-- Example 7.6: `u₁(θ₀; 0, x₀) ≥ ½ ln(n + 4e^{−C₀}) − ½ C₀`, which tends to `∞` as `n → ∞`. -/
theorem u1_lower (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀)
    (h1 : 0 < θ₁) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let Mk : ℝ → ℝ → ℝ → Model Bool := fun Λ₀ Λ₁ K =>
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    ∃ Λ₀ Λ₁ K : ℝ, (Mk Λ₀ Λ₁ K).Standing ∧
      (1 / 2) * log (n + 4 * exp (-C₀)) - C₀ / 2 ≤ (Mk Λ₀ Λ₁ K).u1 S false 0 x0 := by
  intro x0 th R Mk
  obtain ⟨Λ, Λ1, K, hst, hV⟩ := Q76e.v0p_lower C₀ hC n hn θ₀ θ₁ h0 h1 S
  refine ⟨Λ, Λ1, K, hst, ?_⟩
  set M := Mk Λ Λ1 K with hMdef
  have := S.isProb
  have hadm := Q76d.admissible C₀ Λ Λ1 (fun δ => K * δ) θ₀ θ₁ h0 h1 hC n S
  obtain ⟨hA, hhit⟩ := hadm
  have hcf := Q76c.closed_forms C₀ Λ Λ1 (fun δ => K * δ) θ₀ θ₁ h0 h1 R (fun _ _ => exp (-C₀))
    (fun _ => 0)
  have hIh0 : ∀ b r, M.Ih b r 0 = 0 := fun b r => by
    have := (hcf b r).1 0
    rw [this]; ring
  have hT : ((M.T : ℝ≥0) : ℝ) = 1 := by simp [M, Mk]
  have hlog3 : 0 < log 3 := log_pos (by norm_num)
  -- `ū₀(1/2) ≥ V^P_0(θ₁; 1/2)`
  have hu0 : M.V0P S true (1 / 2) ≤ M.u0bar S (1 / 2) := by
    unfold Model.u0bar
    have hcP : M.cP (1 / 2) = 0 := rfl
    rw [hcP, sub_zero]
    exact le_ciSup (Set.finite_range (fun θ : Bool => M.V0P S θ (1 / 2))).bddAbove true
  -- the effort vanishes and the Girsanov measure is `ℙ`
  have halpha : startAt 0 (M.alpha (fun _ _ => false) (fun _ _ => (0:ℝ)))
      = fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ) := by
    funext s ω
    simp only [startAt, Model.alpha, hIh0]
    split_ifs <;> rfl
  have hI : IsItoIntegral (S.filt 0) S.P M.T S.B
      (startAt 0 (M.alpha (fun _ _ => false) (fun _ _ => (0:ℝ)))) (fun _ _ => 0) := by
    rw [halpha]; exact Q76d.isItoIntegral_zero _ _ _ _
  have hQ : M.girsanov S 0 (M.alpha (fun _ _ => false) (fun _ _ => (0:ℝ))) (fun _ _ => 0) = S.P := by
    unfold Model.girsanov
    conv_rhs => rw [← withDensity_one (μ := S.P)]
    congr 1
    funext ω
    simp only [Model.alpha, hIh0]
    simp
  -- the running reward up to `τ = 1/2`
  set ηR : ℝ → ℝ := fun r => if r < 1 / 2 then C₀ else C₀ - log 3 with hηR
  have hηm : Measurable ηR := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hrun : ∫ r in Icc ((0 : ℝ≥0) : ℝ) (((1 / 2 : ℝ≥0) : ℝ≥0) : ℝ),
      (M.Ih false r 0 - (if ((r.toNNReal : ℝ≥0) : ℝ) < 1 / 2 then C₀ else C₀ - log 3)) =
        -C₀ / 2 := by
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hhalf, NNReal.coe_zero, integral_Icc_eq_integral_Ico,
      setIntegral_congr_fun measurableSet_Ico (g := fun _ => -C₀) fun r hr => ?_]
    · rw [setIntegral_const, Real.volume_real_Ico_of_le (by norm_num), smul_eq_mul]; ring
    · simp only [hIh0, Real.coe_toNNReal r hr.1, if_pos hr.2]; ring
  -- the recorded value
  set v : ℝ := -C₀ / 2 + M.u0bar S (1 / 2) with hv
  have hF : ∀ ω,
      ((∫ r in Icc ((0 : ℝ≥0) : ℝ)
          (M.hitTime false 0 x0 (fun s _ => if (s : ℝ) < 1 / 2 then C₀ else C₀ - log 3)
            (fun _ _ => 0) (fun _ _ => 0) ω),
          (M.Ih false r ((fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) r.toNNReal ω) -
            (fun (s : ℝ≥0) (_ : Ω) => if (s : ℝ) < 1 / 2 then C₀ else C₀ - log 3) r.toNNReal ω))
        + (if M.hitTime false 0 x0 (fun s _ => if (s : ℝ) < 1 / 2 then C₀ else C₀ - log 3)
            (fun _ _ => 0) (fun _ _ => 0) ω < M.T
          then M.u0bar S (M.hitTime false 0 x0
            (fun s _ => if (s : ℝ) < 1 / 2 then C₀ else C₀ - log 3) (fun _ _ => 0)
            (fun _ _ => 0) ω) else 0)) = v := by
    intro ω
    rw [hhit ω]
    have hlt : (1 / 2 : ℝ≥0) < M.T := by
      rw [← NNReal.coe_lt_coe, hT]; norm_num
    rw [if_pos hlt]
    simp only
    rw [hrun, hv]
    have hh : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hh]
  have hmem : v ∈ M.valSetWith S (M.u0bar S) false 0 x0 := by
    refine ⟨_, _, _, _, hA, hI, Eventually.of_forall fun ω => ?_, ?_, ?_⟩
    · simp only [hIh0, zero_sub]
      have hm : Measurable (fun r : ℝ => -ηR ((r.toNNReal : ℝ≥0) : ℝ)) :=
        (hηm.comp (measurable_coe_nnreal_real.comp measurable_real_toNNReal)).neg
      refine Measure.integrableOn_of_bounded (M := |C₀| + log 3) measure_Icc_lt_top.ne
        hm.aestronglyMeasurable (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_neg]
      show |ηR _| ≤ _
      have := abs_nonneg C₀
      by_cases hr : ((r.toNNReal : ℝ≥0) : ℝ) < 1 / 2
      · simp only [hηR, if_pos hr]; linarith
      · simp only [hηR, if_neg hr]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos hlog3]
    · rw [hQ]
      simp only [hF]
      exact integrable_const _
    · rw [hQ]
      simp only [hF, integral_const, probReal_univ, smul_eq_mul, one_mul]
  -- the value set is bounded above
  obtain ⟨Cu, hCu, hbu⟩ := Q36c.u0bar_bound 1 C₀ Λ
  have hg : ∀ s : ℝ, 0 ≤ s → s < M.T → M.u0bar S s ≤ Cu * Real.sqrt ((M.T : ℝ) - s) := by
    intro s hs0 hsT
    have := hbu M rfl rfl rfl hst.a22 hst.a31.a27 S s hs0 hsT
    have hcP : M.cP s = 0 := rfl
    rw [hcP, add_zero] at this
    exact (le_abs_self _).trans this
  obtain ⟨C1, _, hb1⟩ := Q76f.val_le 1 C₀ Λ
  have hx0L : x0 ≤ M.Lbar false (0 : ℝ≥0) := by
    have : M.Lbar false (0 : ℝ≥0) = -exp (-C₀) := by
      show ∫ s in ((0 : ℝ≥0) : ℝ)..((M.T : ℝ≥0) : ℝ), -exp (-C₀) = _
      rw [hT]; simp
    rw [this]
    show -2 * exp (-C₀) ≤ -exp (-C₀)
    have := exp_pos (-C₀); linarith
  have hT0 : (0 : ℝ≥0) < M.T := by rw [← NNReal.coe_lt_coe, hT]; norm_num
  have hbdd : BddAbove (M.valSetWith S (M.u0bar S) false 0 x0) :=
    ⟨_, fun w hw => hb1 M rfl rfl rfl hst.a22 S (M.u0bar S) Cu hCu.le hg false 0 x0 hT0 hx0L w hw⟩
  -- conclusion
  show 1 / 2 * log (n + 4 * exp (-C₀)) - C₀ / 2 ≤
    sSup (M.valSetWith S (M.u0bar S) false (0 : ℝ).toNNReal x0)
  rw [Real.toNNReal_zero]
  refine le_trans ?_ (le_csSup hbdd hmem)
  rw [hv]
  have := hV.trans hu0
  linarith

end Q76g
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀)
    (h1 : 0 < θ₁) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let Mk : ℝ → ℝ → ℝ → Model Bool := fun Λ₀ Λ₁ K =>
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    ∃ Λ₀ Λ₁ K : ℝ, (Mk Λ₀ Λ₁ K).Standing ∧
      (1 / 2) * log (n + 4 * exp (-C₀)) - C₀ / 2 ≤ (Mk Λ₀ Λ₁ K).u1 S false 0 x0 :=
  DynPrincipalAgent.HJB.Q76g.u1_lower C₀ hC n hn θ₀ θ₁ h0 h1 S
