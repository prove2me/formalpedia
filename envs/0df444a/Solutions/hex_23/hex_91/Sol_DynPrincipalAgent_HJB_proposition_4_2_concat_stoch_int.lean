-- Prove2me | solution 1 for DynPrincipalAgent.HJB.proposition_4_2_concat_stoch_int
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:05:55.091701+00:00
-- url     : https://prove2.me/submissions/18dfcf13-1a3e-471f-b9e1-dfecb33861f0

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
import Theorems.hex_17.hex_b8.Thm_DynPrincipalAgent_HJB_ito_exists_filt
import Theorems.hex_24.hex_1b.Thm_DynPrincipalAgent_HJB_ito_indicator_pullout
import Theorems.hex_53.hex_1f.Thm_DynPrincipalAgent_HJB_exp_bmo_unit_mean
import Theorems.hex_b7.hex_3b.Thm_Peng1990_SMP_ito_congr_integrand
import Theorems.hex_17.hex_7f.Thm_Peng1990_SMP_ito_zero_at_zero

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

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K2a

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The cut `1_A 1_{(a,b]} G`. -/
lemma cut_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ} (hG : IsStronglyProgressive 𝓕 G)
    {A : Set Ω} {a b : ℝ≥0} (hA : MeasurableSet[𝓕 a] A) :
    IsStronglyProgressive 𝓕 (fun s ω => if a < s ∧ s ≤ b then A.indicator (G s) ω else 0) := by
  classical
  intro i
  let _ : MeasurableSpace Ω := 𝓕 i
  by_cases hai : a ≤ i
  · have hS : MeasurableSet {q : Iic i × Ω | (a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b) ∧ q.2 ∈ A} :=
      (((measurableSet_lt measurable_const measurable_subtype_coe).inter
        (measurableSet_le measurable_subtype_coe measurable_const)).preimage measurable_fst).inter
        (measurable_snd ((𝓕.mono hai) _ hA))
    have heq : (fun q : Iic i × Ω => if a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b then
        A.indicator (G q.1) q.2 else 0) = fun q =>
        if (a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b) ∧ q.2 ∈ A then G q.1 q.2 else 0 := by
      funext q
      by_cases h1 : a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b
      · by_cases h2 : q.2 ∈ A
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    rw [heq]
    exact StronglyMeasurable.ite hS (hG i) stronglyMeasurable_const
  · have heq : (fun q : Iic i × Ω => if a < (q.1 : ℝ≥0) ∧ (q.1 : ℝ≥0) ≤ b then
        A.indicator (G q.1) q.2 else 0) = fun _ => 0 := by
      funext q
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hai (le_of_lt (lt_of_lt_of_le h1 q.1.2))
    rw [heq]; exact stronglyMeasurable_const

lemma cut_abs (G : ℝ≥0 → Ω → ℝ) (A : Set Ω) (a b s : ℝ≥0) (ω : Ω) :
    |(if a < s ∧ s ≤ b then A.indicator (G s) ω else 0)| ≤ |G s ω| := by
  split_ifs
  · by_cases h : ω ∈ A
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  · simp

lemma cut_L2F {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG : L2F 𝓕 P T G) {A : Set Ω} {a b : ℝ≥0} (hA : MeasurableSet[𝓕 a] A) :
    L2F 𝓕 P T (fun s ω => if a < s ∧ s ≤ b then A.indicator (G s) ω else 0) := by
  refine ⟨cut_prog hG.1 hA, lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_) hG.2⟩
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (cut_abs G A a b _ ω)) 2

/-- Conditional unit mean of a BMO stochastic exponential: for `A ∈ 𝓕ᵗₛ`,
`E[1_A exp(∫ₛᵀ β dB - ½ ∫ₛᵀ β²)] = P(A)`. -/
theorem cond_unit_mean (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[S.filt t s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I T ω - I s ω - (1 / 2) * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P = S.P A := by
  have := S.isProb
  set P := S.P with hPdef
  set G := startAt t β with hGdef
  have hG : L2F (S.filt t) P T G := hI.1
  set G' : ℝ≥0 → Ω → ℝ := fun r ω => if s < r ∧ r ≤ T then A.indicator (G r) ω else 0
    with hG'def
  have hG'L : L2F (S.filt t) P T G' := cut_L2F hG hA
  have h0' : ∀ r : ℝ≥0, r < t → ∀ ω, G' r ω = 0 := by
    intro r hr ω
    simp only [hG'def]
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact absurd (lt_of_lt_of_le h1 (le_of_lt (lt_of_lt_of_le hr hts))) (lt_irrefl _)
  obtain ⟨J', hJ'⟩ := DynPrincipalAgent.HJB.ito_exists_filt S t T G' hG'L h0'
  have hstart : startAt t G' = G' := by
    funext r ω; simp only [startAt]; split_ifs with h
    · rfl
    · exact (h0' r (not_le.1 h) ω).symm
  have hpull := DynPrincipalAgent.HJB.ito_indicator_pullout S hsT le_rfl hA hI hJ'
  have hJ't := Conv.ito_eq_zero_at S ht hJ' h0'
  have hbmo' : ∀ u : ℝ≥0, t ≤ u → u ≤ T → ∀ A' : Set Ω, MeasurableSet[S.filt t u] A' →
      ∫⁻ ω in A', ∫⁻ r in Icc (u : ℝ) T, ‖G' r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K * P A' := by
    intro u h1 h2 A' hA'
    refine le_trans (lintegral_mono fun ω => lintegral_mono fun r => ?_) (hβ u h1 h2 A' hA')
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    refine pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal ?_) 2
    refine (cut_abs G A s T _ ω).trans ?_
    simp only [hGdef, startAt]; split_ifs <;> simp
  have hK1 := DynPrincipalAgent.HJB.exp_bmo_unit_mean S t T ht G' J' K hbmo'
    (by rw [hstart]; exact hJ')
  -- the energy of the cut
  have hE : ∀ ω, ∫ r in Icc (t : ℝ) T, (G' r.toNNReal ω) ^ 2 =
      A.indicator (fun ω => ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have h1 : ∫ r in Icc (t : ℝ) T, (G' r.toNNReal ω) ^ 2 =
          ∫ r in Icc (t : ℝ) T, (Ioc (s : ℝ) T).indicator (fun r => (β r.toNNReal ω) ^ 2) r := by
        refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
        have hr0 : (0 : ℝ) ≤ r := le_trans t.2 hr.1
        have htr : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0).2 hr.1
        have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
        simp only [hG'def, hGdef, startAt, htr, if_true, indicator_of_mem hω]
        by_cases hsr : (s : ℝ) < r
        · have hsr' : s < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hsr
          rw [if_pos ⟨hsr', hrT⟩, indicator_of_mem (show r ∈ Ioc (s : ℝ) T from ⟨hsr, hr.2⟩)]
        · have hsr' : ¬ s < r.toNNReal := fun h => hsr (Real.lt_toNNReal_iff_coe_lt.1 h)
          rw [if_neg (fun h => hsr' h.1), indicator_of_notMem (fun h => hsr h.1)]
          simp
      rw [h1, setIntegral_indicator measurableSet_Ioc,
        show Icc (t : ℝ) T ∩ Ioc (s : ℝ) T = Ioc (s : ℝ) T from
          inter_eq_right.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by exact_mod_cast hts) le_rfl)),
        integral_Icc_eq_integral_Ioc]
    · rw [indicator_of_notMem hω]
      have : ∀ r : ℝ, (G' r.toNNReal ω) ^ 2 = 0 := fun r => by
        simp only [hG'def, indicator_of_notMem hω]; split_ifs <;> simp
      simp [this]
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp
      (J' T ω - J' t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (G' r.toNNReal ω) ^ 2)) =
      A.indicator (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I s ω - (1 / 2) * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2))) ω +
      Aᶜ.indicator (fun _ => 1) ω := by
    filter_upwards [hpull, hJ't] with ω h1 h2
    rw [h1, h2, hE ω]
    by_cases hω : ω ∈ A
    · simp [indicator_of_mem hω, hω]
    · simp [indicator_of_notMem hω, hω]
  have hAm : MeasurableSet A := (S.filt t).le s _ hA
  rw [lintegral_congr_ae hae, lintegral_add_right _ (measurable_const.indicator hAm.compl),
    lintegral_indicator hAm, lintegral_indicator hAm.compl] at hK1
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at hK1
  have hsum : P A + P Aᶜ = 1 := prob_add_prob_compl hAm
  have hne : P Aᶜ ≠ ⊤ := measure_ne_top _ _
  rw [← hsum] at hK1
  exact (ENNReal.add_left_inj hne).1 hK1

end K2a
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace Q42g

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **A stochastic integral does not move where the integrand vanishes.** If `I = ∫ G dB` (for the
filtration `𝔽^t`) and `G_s = 0` for `a < s < b`, then `I_b = I_a` almost surely. -/
theorem ito_flat (S : Setting Ω) {t T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {G I : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hG : ∀ s ω, a < s → s < b → G s ω = 0) :
    I b =ᵐ[S.P] I a := by
  have hPprob := S.isProb
  set H' : ℝ≥0 → Ω → ℝ := fun s ω => if a < s ∧ s ≤ b then (univ : Set Ω).indicator (G s) ω else 0
    with hH'
  have hL2 : L2F (S.filt t) S.P T H' := K2a.cut_L2F hI.1 MeasurableSet.univ
  have h0 : IsItoIntegral (S.filt t) S.P T S.B (fun _ _ => 0) (fun _ _ => 0) := ito_zero
  have hnull : ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P
      ({(b : ℝ)} ×ˢ (univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod]
    have : (volume.restrict (Icc 0 (T : ℝ))) {(b : ℝ)} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans Real.volume_singleton.le) bot_le
    rw [this, zero_mul]
  have hae : ∀ᵐ q : ℝ × Ω ∂((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).prod S.P,
      (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) q.1.toNNReal q.2 = H' q.1.toNNReal q.2 := by
    refine (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun q hq => ?_
    simp only [mem_prod, mem_singleton_iff, mem_univ, and_true] at hq
    simp only [hH', indicator_univ]
    split_ifs with h
    · rcases h.2.lt_or_eq with hlt | heq
      · exact (hG _ q.2 h.1 hlt).symm
      · exfalso
        have hbpos : (0 : ℝ≥0) < b := lt_of_le_of_lt (zero_le (a := a)) (heq ▸ h.1)
        have hq0 : 0 < q.1 := by
          by_contra hneg
          rw [not_lt] at hneg
          rw [Real.toNNReal_of_nonpos hneg] at heq
          exact (ne_of_gt hbpos) heq.symm
        apply hq
        rw [← heq, Real.coe_toNNReal _ hq0.le]
    · rfl
  have hJ' : IsItoIntegral (S.filt t) S.P T S.B H' (fun _ _ => 0) := ito_congr_integrand h0 hL2 hae
  have hp := ito_indicator_pullout S hab hbT MeasurableSet.univ hI hJ'
  filter_upwards [hp] with ω hω
  simp only [indicator_univ] at hω
  linarith

end Q42g
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace Q23

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `B^t_k` is `𝓕^t_i`-measurable for `k ≤ i`. -/
lemma shiftB_meas (S : Setting Ω) (t : ℝ≥0) {k i : ℝ≥0} (hki : k ≤ i) :
    Measurable[S.filt t i] (S.shiftB t k) := by
  have h := (Filtration.stronglyAdapted_natural
    (u := S.shiftB t) (fun _ => ((S.meas _).sub (S.meas _)).stronglyMeasurable) k)
  exact (h.mono ((S.filt t).mono hki)).measurable

/-- **Nested shifted filtrations.** For `t ≤ t'`, `𝓕^{t'}_s ⊆ 𝓕^t_s` for every `s`. -/
theorem filt_anti (S : Setting Ω) {t t' : ℝ≥0} (htt' : t ≤ t') (s : ℝ≥0) :
    S.filt t' s ≤ S.filt t s := by
  show (⨆ j ≤ s, MeasurableSpace.comap (S.shiftB t' j) _) ≤ S.filt t s
  refine iSup₂_le fun j hj => ?_
  refine Measurable.comap_le ?_
  by_cases hts : t' ≤ s
  · have heq : S.shiftB t' j = fun ω => S.shiftB t (max j t') ω - S.shiftB t t' ω := by
      funext ω
      simp only [Setting.shiftB, max_eq_left (le_max_of_le_right htt' : t ≤ max j t'),
        max_eq_left htt']
      ring
    rw [heq]
    exact (shiftB_meas S t (max_le hj hts)).sub (shiftB_meas S t hts)
  · have heq : S.shiftB t' j = fun _ => 0 := by
      funext ω
      simp only [Setting.shiftB]
      rw [max_eq_right (le_trans hj (le_of_lt (not_le.1 hts)))]
      ring
    rw [heq]; exact measurable_const

/-- **Itô integrals and larger filtrations.** If `J` is the Itô integral of `H` for a filtration `𝓕`,
it is also the Itô integral of `H` for every larger filtration `𝓖 ≥ 𝓕`. -/
theorem ito_mono {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h𝓕𝓖 : ∀ s, 𝓕 s ≤ 𝓖 s) {P : Measure Ω}
    {T : ℝ≥0} {W H J : ℝ≥0 → Ω → ℝ} (hJ : IsItoIntegral 𝓕 P T W H J) :
    IsItoIntegral 𝓖 P T W H J := by
  obtain ⟨⟨hprog, hsq⟩, hadapt, Hs, hconv, hconvJ⟩ := hJ
  refine ⟨⟨fun i => (hprog i).mono ?_, hsq⟩, fun i => (hadapt i).mono (h𝓕𝓖 i), ?_⟩
  · exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (h𝓕𝓖 i))
  · let Gs : ℕ → SimpleIntegrand 𝓖 P T := fun m =>
      { r := (Hs m).r, t := (Hs m).t, mono := (Hs m).mono, start := (Hs m).start,
        finish := (Hs m).finish, ξ := (Hs m).ξ,
        meas := fun i => ((Hs m).meas i).mono (h𝓕𝓖 _), sq := (Hs m).sq }
    exact ⟨Gs, hconv, hconvJ⟩

end Q23
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42h

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Itô integrals are determined up to versions.** An adapted version of an Itô integral is again
an Itô integral of the same integrand. -/
theorem ito_version {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {W H J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral 𝓕 P T W H J) (hJ' : StronglyAdapted 𝓕 J')
    (hver : ∀ s ≤ T, J' s =ᵐ[P] J s) : IsItoIntegral 𝓕 P T W H J' := by
  obtain ⟨hL2, -, Hs, hconv, hconvJ⟩ := hJ
  refine ⟨hL2, hJ', Hs, hconv, fun s hs => ?_⟩
  refine (hconvJ s hs).congr fun m => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hver s hs] with ω hω
  rw [hω]

/-- **Concatenated sensitivity, stochastic integral** (proof of Proposition 4.2 (ii), Step 1). Let
`t ≤ t₁ ≤ T` and let `J₁` be a continuous version of `∫ Z dB` on `[t₁, T]` for `𝔽^{t₁}`. The
concatenated sensitivity `Z^δ = 0` on `[t, t₁)`, `Z` on `[t₁, T]` has the continuous version
`J_s = J₁_{s ∨ t₁} − J₁_{t₁}` of `∫ Z^δ dB` on `[t, T]` for `𝔽^t`. -/
theorem concat_stochInt {Θ : Type} (M : Model Θ) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) {Z J₁ : ℝ≥0 → Ω → ℝ} (hJ₁ : M.IsStochInt S t₁ Z J₁) :
    M.IsStochInt S t (fun r ω => if r < t₁ then 0 else Z r ω)
      (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) := by
  obtain ⟨hI₁, hcont⟩ := hJ₁
  have hst : startAt t (fun r ω => if r < t₁ then 0 else Z r ω) = startAt t₁ Z := by
    funext r ω
    simp only [startAt]
    by_cases h : t₁ ≤ r
    · rw [if_pos (htt₁.trans h), if_neg (not_lt.2 h), if_pos h]
    · rw [if_neg h, if_pos (lt_of_not_ge h)]
      split_ifs <;> rfl
  -- `J₁` does not move on `[0, t₁]`
  have hflat : ∀ s ≤ t₁, J₁ s =ᵐ[S.P] 0 := by
    intro s hs
    have h1 := Q42g.ito_flat S (zero_le (a := s)) (hs.trans ht₁T) hI₁
      (fun r ω _ hr => by
        simp only [startAt]
        rw [if_neg (not_le.2 (lt_of_lt_of_le hr hs))])
    filter_upwards [h1, ito_zero_at_zero hI₁] with ω hω h0
    rw [hω, h0]
  refine ⟨?_, ?_⟩
  · rw [hst]
    refine ito_version (Q23.ito_mono (fun s => Q23.filt_anti S htt₁ s) hI₁) ?_ ?_
    · intro s
      by_cases h : s < t₁
      · have : (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω) = fun _ => (0 : ℝ) := by
          funext ω; rw [max_eq_right h.le, sub_self]
        show StronglyMeasurable[S.filt t s] (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω)
        rw [this]; exact stronglyMeasurable_const
      · have hle : t₁ ≤ s := not_lt.1 h
        have : (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω) = fun ω => J₁ s ω - J₁ t₁ ω := by
          funext ω; rw [max_eq_left hle]
        show StronglyMeasurable[S.filt t s] (fun ω => J₁ (max s t₁) ω - J₁ t₁ ω)
        rw [this]
        refine StronglyMeasurable.mono ?_ (Q23.filt_anti S htt₁ s)
        exact (hI₁.2.1 s).sub ((hI₁.2.1 t₁).mono ((S.filt t₁).mono hle))
    · intro s hs
      by_cases h : s < t₁
      · filter_upwards [hflat s h.le] with ω hω
        simp only [max_eq_right h.le, sub_self, hω, Pi.zero_apply]
      · have hle : t₁ ≤ s := not_lt.1 h
        filter_upwards [hflat t₁ le_rfl] with ω hω
        simp only [max_eq_left hle, hω, Pi.zero_apply, sub_zero]
  · filter_upwards [hcont] with ω hω
    have hmap : MapsTo (fun s : ℝ≥0 => max s t₁) (Icc t M.T) (Icc t₁ M.T) :=
      fun s hs => ⟨le_max_right _ _, max_le hs.2 ht₁T⟩
    exact (hω.comp (continuous_id.max continuous_const).continuousOn hmap).sub continuousOn_const

end Q42h
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} (M : Model Θ) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) {Z J₁ : ℝ≥0 → Ω → ℝ} (hJ₁ : M.IsStochInt S t₁ Z J₁) :
    M.IsStochInt S t (fun r ω => if r < t₁ then 0 else Z r ω)
      (fun s ω => J₁ (max s t₁) ω - J₁ t₁ ω) :=
  DynPrincipalAgent.HJB.Q42h.concat_stochInt M S htt₁ ht₁T hJ₁
