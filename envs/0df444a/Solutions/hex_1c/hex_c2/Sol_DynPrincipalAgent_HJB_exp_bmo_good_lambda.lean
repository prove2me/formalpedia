-- Prove2me | solution 1 for DynPrincipalAgent.HJB.exp_bmo_good_lambda
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:46:28.743151+00:00
-- url     : https://prove2.me/submissions/0acd3502-232e-4730-ab84-a67b0c40d98d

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
import Theorems.hex_30.hex_14.Thm_DynPrincipalAgent_HJB_exp_bmo_ainf
import Theorems.hex_a7.hex_c5.Thm_DynPrincipalAgent_HJB_exp_bmo_mart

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



open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace Grid

/-- The uniform grid `t = p₀ < p₁ < ⋯ < p_N = T`. -/
noncomputable def gp (t T : ℝ≥0) (N j : ℕ) : ℝ≥0 := t + (T - t) * ((j : ℝ≥0) / N)

variable {t T : ℝ≥0} {N : ℕ}

lemma gp_coe (htT : t ≤ T) (j : ℕ) :
    (gp t T N j : ℝ) = t + ((T : ℝ) - t) * ((j : ℝ) / N) := by
  simp [gp, NNReal.coe_sub htT]

lemma gp_zero : gp t T N 0 = t := by simp [gp]

lemma gp_last (hN : N ≠ 0) (htT : t ≤ T) : gp t T N N = T := by
  rw [gp, div_self (show (N : ℝ≥0) ≠ 0 by exact_mod_cast hN), mul_one, add_tsub_cancel_of_le htT]

lemma le_gp (j : ℕ) : t ≤ gp t T N j := le_self_add

lemma gp_mono (htT : t ≤ T) : Monotone (gp t T N) := by
  intro j k h
  rw [← NNReal.coe_le_coe, gp_coe htT, gp_coe htT]
  have : (T : ℝ) - t ≥ 0 := sub_nonneg.2 (by exact_mod_cast htT)
  gcongr

lemma gp_strictMono (htT : t < T) (hN : N ≠ 0) : StrictMono (gp t T N) := by
  intro j k h
  rw [← NNReal.coe_lt_coe, gp_coe htT.le, gp_coe htT.le]
  have h1 : (T : ℝ) - t > 0 := sub_pos.2 (by exact_mod_cast htT)
  have h2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h3 : (j : ℝ) / N < k / N := div_lt_div_of_pos_right (by exact_mod_cast h) h2
  nlinarith

lemma gp_le (htT : t ≤ T) {j : ℕ} (hj : j ≤ N) : gp t T N j ≤ T := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; have : j = 0 := by omega
    subst this; simpa [gp_zero] using htT
  · calc gp t T N j ≤ gp t T N N := gp_mono htT hj
      _ = T := gp_last h.ne' htT

lemma gp_succ (htT : t ≤ T) (j : ℕ) :
    (gp t T N (j + 1) : ℝ) = gp t T N j + ((T : ℝ) - t) / N := by
  rw [gp_coe htT, gp_coe htT]; push_cast; ring

/-- A downward closed subset of `range N` is an initial segment. -/
lemma filter_range_eq {P : ℕ → Prop} [DecidablePred P] (hP : ∀ j k, j ≤ k → P k → P j) :
    ∀ N : ℕ, (Finset.range N).filter P = Finset.range ((Finset.range N).filter P).card := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hN : P N
    · have hall : (Finset.range N).filter P = Finset.range N := by
        rw [Finset.filter_eq_self]
        intro j hj
        exact hP j N (le_of_lt (Finset.mem_range.1 hj)) hN
      rw [if_pos hN, hall, Finset.card_insert_of_notMem (by simp), Finset.card_range,
        Finset.range_add_one]
    · rw [if_neg hN]; exact ih

lemma lt_card_iff {P : ℕ → Prop} [DecidablePred P] (hP : ∀ j k, j ≤ k → P k → P j) (N j : ℕ) :
    j < ((Finset.range N).filter P).card ↔ j < N ∧ P j := by
  rw [← Finset.mem_range, ← filter_range_eq hP N, Finset.mem_filter, Finset.mem_range]

lemma card_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ((Finset.range N).filter P).card ≤ N :=
  le_trans (Finset.card_filter_le _ _) (by simp)

/-- Telescoping along an initial segment. -/
lemma sum_tele (x : ℕ → ℝ) {K N : ℕ} (hK : K ≤ N) :
    ∑ j ∈ Finset.range N, (if j < K then x (j + 1) - x j else 0) = x K - x 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have : (Finset.range N).filter (fun j => j < K) = Finset.range K := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.sum_range_sub]

section Stop

variable {Ω : Type} (q : ℝ≥0 → Ω → ℝ≥0∞) (n : ℝ≥0∞) (t T : ℝ≥0) (N : ℕ)

open Classical in
/-- Number of grid points before the energy first exceeds `n`. -/
noncomputable def cnt (ω : Ω) : ℕ :=
  ((Finset.range N).filter (fun j => q (gp t T N j) ω ≤ n)).card

/-- The grid stopping time. -/
noncomputable def tau (ω : Ω) : ℝ≥0 := gp t T N (cnt q n t T N ω)

variable {q n t T N}

lemma cnt_spec (hq : ∀ ω, Monotone (q · ω)) (htT : t ≤ T) (ω : Ω) (j : ℕ) :
    j < cnt q n t T N ω ↔ j < N ∧ q (gp t T N j) ω ≤ n := by
  classical
  unfold cnt
  convert lt_card_iff (P := fun j => q (gp t T N j) ω ≤ n)
    (fun j k hjk hk => le_trans (hq ω (gp_mono htT hjk)) hk) N j

lemma cnt_le (ω : Ω) : cnt q n t T N ω ≤ N := by
  classical
  unfold cnt; exact card_le _ N

lemma tau_le (htT : t ≤ T) (ω : Ω) : tau q n t T N ω ≤ T := gp_le htT (cnt_le ω)

lemma le_tau (ω : Ω) : t ≤ tau q n t T N ω := le_gp _

/-- On `(t, T]`, the sum of the grid cuts is the indicator of `r ≤ τ`. -/
lemma sum_cells (hq : ∀ ω, Monotone (q · ω)) (htT : t < T) (hN : N ≠ 0) (ω : Ω) {r : ℝ≥0}
    (hr1 : t < r) (hr2 : r ≤ T) (g : ℝ) :
    ∑ j ∈ Finset.range N, (if gp t T N j < r ∧ r ≤ gp t T N (j + 1) then
      (if q (gp t T N j) ω ≤ n then g else 0) else 0) =
      if r ≤ tau q n t T N ω then g else 0 := by
  classical
  have hsm := gp_strictMono htT hN (t := t) (T := T)
  -- the cell containing `r`
  set F := (Finset.range (N + 1)).filter (fun j => gp t T N j < r) with hF
  have hFne : F.Nonempty := ⟨0, by simp [hF, gp_zero, hr1]⟩
  set j₀ := F.max' hFne with hj₀
  have hj₀F : j₀ ∈ F := F.max'_mem hFne
  have hj₀lt : gp t T N j₀ < r := (Finset.mem_filter.1 hj₀F).2
  have hj₀N : j₀ < N := by
    have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hj₀F).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
    · exact h
    · exfalso; rw [h, gp_last hN htT.le] at hj₀lt; exact absurd hr2 (not_le.2 hj₀lt)
  have hj₀le : r ≤ gp t T N (j₀ + 1) := by
    by_contra h
    have hmem : j₀ + 1 ∈ F := Finset.mem_filter.2 ⟨by simp; omega, not_le.1 h⟩
    have := F.le_max' _ hmem
    omega
  have hcell : ∀ j, (gp t T N j < r ∧ r ≤ gp t T N (j + 1)) ↔ j = j₀ := by
    intro j
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy j j₀ with h | h | h
      · exfalso
        have : gp t T N (j + 1) ≤ gp t T N j₀ := hsm.monotone (by omega)
        exact absurd (lt_of_le_of_lt (h2.trans this) hj₀lt) (lt_irrefl _)
      · exact h
      · exfalso
        have : gp t T N (j₀ + 1) ≤ gp t T N j := hsm.monotone (by omega)
        exact absurd (lt_of_le_of_lt (hj₀le.trans this) h1) (lt_irrefl _)
    · rintro rfl; exact ⟨hj₀lt, hj₀le⟩
  rw [Finset.sum_eq_single j₀]
  · rw [if_pos ⟨hj₀lt, hj₀le⟩]
    have key : q (gp t T N j₀) ω ≤ n ↔ r ≤ tau q n t T N ω := by
      rw [show (q (gp t T N j₀) ω ≤ n) ↔ (j₀ < N ∧ q (gp t T N j₀) ω ≤ n) from
        ⟨fun h => ⟨hj₀N, h⟩, fun h => h.2⟩, ← cnt_spec hq htT.le ω j₀]
      constructor
      · intro h
        exact hj₀le.trans (hsm.monotone (by omega))
      · intro h
        exact hsm.lt_iff_lt.1 (lt_of_lt_of_le hj₀lt h)
    by_cases h : q (gp t T N j₀) ω ≤ n
    · rw [if_pos h, if_pos (key.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]
  · intro j _ hj
    rw [if_neg (fun h => hj ((hcell j).1 h))]
  · intro h; exact absurd (Finset.mem_range.2 hj₀N) h

/-- As the grid is refined, `r ≤ τ_N` becomes equivalent to `q(r) ≤ n`. -/
lemma tau_conv (hq : ∀ ω, Monotone (q · ω)) (htT : t < T) (ω : Ω) {r : ℝ≥0}
    (hr1 : t < r) (hr2 : r ≤ T) (hlc : n < q r ω → ∃ s < r, n < q s ω) :
    ∀ᶠ N in atTop, (r ≤ tau q n t T N ω ↔ q r ω ≤ n) := by
  by_cases hqr : q r ω ≤ n
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    simp only [hqr, iff_true]
    by_contra h
    push_neg at h
    have hK := cnt_le (q := q) (n := n) (t := t) (T := T) (N := N) ω
    have hKN : cnt q n t T N ω < N := by
      rcases lt_or_eq_of_le hK with h' | h'
      · exact h'
      · exfalso
        simp only [tau, h', gp_last (show N ≠ 0 by omega) htT.le] at h
        exact absurd hr2 (not_le.2 h)
    have := (cnt_spec hq htT.le ω (cnt q n t T N ω)).2 ⟨hKN, le_trans (hq ω (le_of_lt h)) hqr⟩
    exact lt_irrefl _ this
  · obtain ⟨s, hsr, hs⟩ := hlc (not_le.1 hqr)
    have hpos : (0 : ℝ) < r - s := sub_pos.2 (by exact_mod_cast hsr)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((T : ℝ) - t) / (r - s))
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    simp only [hqr, iff_false, not_le]
    have hN1 : N ≠ 0 := by have := le_trans (le_max_right N₀ 1) hN; omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN1
    have hmesh : ((T : ℝ) - t) / N < r - s := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hpos] at hN₀
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left N₀ 1) hN
      nlinarith
    by_contra h
    push_neg at h
    set K := cnt q n t T N ω with hK
    rcases Nat.eq_zero_or_pos K with hK0 | hK0
    · simp only [tau, ← hK, hK0, gp_zero] at h
      exact absurd hr1 (not_lt.2 h)
    · have hprev := (cnt_spec (n := n) (N := N) hq htT.le ω (K - 1)).1 (by rw [← hK]; omega)
      have hgp : (gp t T N (K - 1) : ℝ) = gp t T N K - ((T : ℝ) - t) / N := by
        have := gp_succ (N := N) htT.le (K - 1)
        rw [Nat.sub_add_cancel hK0] at this
        linarith
      have hle : (r : ℝ) ≤ gp t T N K := by exact_mod_cast h
      have hsp : s ≤ gp t T N (K - 1) := by
        rw [← NNReal.coe_le_coe, hgp]; linarith
      exact absurd (le_trans (hq ω hsp) hprev.2) (not_le.2 hs)

end Stop

end Grid
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K2h

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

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

/-- An equality `∫_A Y = P(A)` for all `A ∈ m` gives `∫ g Y = ∫ g` for every `m`-measurable `g`. -/
lemma mult_eq_of_set {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : Measurable Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, Y ω ∂P = P A) {g : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) : ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂P := by
  have heq : (P.withDensity Y).trim hm = P.trim hm := by
    refine Measure.ext fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm _ hA)]
    exact h A hA
  calc ∫⁻ ω, g ω * Y ω ∂P = ∫⁻ ω, g ω ∂(P.withDensity Y) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hY (hg.mono hm le_rfl)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω, g ω ∂((P.withDensity Y).trim hm) := (lintegral_trim hm hg).symm
    _ = ∫⁻ ω, g ω ∂(P.trim hm) := by rw [heq]
    _ = ∫⁻ ω, g ω ∂P := lintegral_trim hm hg

lemma ofReal_int_le {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
  calc ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun ω => le_max_left _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun ω => le_max_right _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
        congr 1; funext ω
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]; exact max_eq_left (by positivity)

/-- The remaining energy `∫ₐᵀ |β|²` as a function of `ω`, for `a ≥ t`. -/
lemma rem_meas {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) :
    Measurable (fun ω => ∫⁻ r in Icc a T, ‖β r.toNNReal ω‖ₑ ^ 2) := by
  have hj : Measurable (fun p : ℝ × Ω => ‖startAt t β (min p.1.toNNReal T) p.2‖ₑ ^ 2) :=
    (Conv.prog_joint hG T).measurable.enorm.pow_const 2
  have := hj.lintegral_prod_left' (μ := volume.restrict (Icc a T))
  convert this using 1
  funext ω
  refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  simp only [Conv.min_toNNReal hr.2, startAt, htr, if_true]

lemma path_aesm {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => (β r.toNNReal ω) ^ 2) (volume.restrict (Icc a T)) := by
  have h0 : Measurable (fun r : ℝ => (startAt t β (min r.toNNReal T) ω) ^ 2) :=
    (Measurable.of_uncurry_right (f := fun (r : ℝ) (ω : Ω) => startAt t β (min r.toNNReal T) ω)
      (Conv.prog_joint hG T).measurable).pow_const 2
  refine h0.aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun r hr => ?_))
  have htr : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans ha hr.1))).2 (le_trans ha hr.1)
  simp only [Conv.min_toNNReal hr.2, startAt, htr, if_true]

lemma int_eq_toReal {𝓕 : Filtration ℝ≥0 mΩ} {t T : ℝ≥0} {β : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 (startAt t β)) {a : ℝ} (ha : (t : ℝ) ≤ a) (ω : Ω) :
    ∫ r in Icc a T, (β r.toNNReal ω) ^ 2 = (∫⁻ r in Icc a T, ‖β r.toNNReal ω‖ₑ ^ 2).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r => sq_nonneg _) (path_aesm hG ha ω)]
  congr 1
  refine lintegral_congr fun r => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end K2h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace K2d

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma cnt_meas (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {G : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive (S.filt t) G) (n : ℝ≥0∞) (M j : ℕ) :
    MeasurableSet[S.filt t (Grid.gp t T M j)] {ω | j < Grid.cnt (Cut.qq G) n t T M ω} := by
  have heq : {ω | j < Grid.cnt (Cut.qq G) n t T M ω} =
      {ω | j < M ∧ Cut.qq G (Grid.gp t T M j) ω ≤ n} := by
    ext ω; exact Grid.cnt_spec (Cut.qq_mono G) htT ω j
  rw [heq]
  by_cases hj : j < M
  · simp only [hj, true_and]
    set i := Grid.gp t T M j
    have h1 := Cut.qq_prog hG i
    have h2 : Measurable[S.filt t i, Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun ω => ((⟨i, mem_Iic.2 le_rfl⟩ : Iic i), ω)) := by
      refine Measurable.prodMk ?_ ?_
      · exact measurable_const
      · exact measurable_id
    exact measurableSet_le (h1.comp h2) measurable_const
  · simp [hj]

lemma cnt_eq_meas (S : Setting Ω) {t T : ℝ≥0} (htT : t ≤ T) {G : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive (S.filt t) G) (n : ℝ≥0∞) (M j : ℕ) :
    MeasurableSet[S.filt t (Grid.gp t T M j)] {ω | Grid.cnt (Cut.qq G) n t T M ω = j} := by
  have heq : {ω | Grid.cnt (Cut.qq G) n t T M ω = j} =
      {ω | j < Grid.cnt (Cut.qq G) n t T M ω}ᶜ ∩ {ω | j ≤ Grid.cnt (Cut.qq G) n t T M ω} := by
    ext ω; simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]; omega
  rw [heq]
  refine (cnt_meas S htT hG n M j).compl.inter ?_
  cases j with
  | zero => simp
  | succ i =>
    have h := cnt_meas S htT hG n M i
    have hle : S.filt t (Grid.gp t T M i) ≤ S.filt t (Grid.gp t T M (i + 1)) :=
      (S.filt t).mono (Grid.gp_mono htT (Nat.le_succ i))
    have h' := hle _ h
    have hs : {ω | i + 1 ≤ Grid.cnt (Cut.qq G) n t T M ω} = {ω | i < Grid.cnt (Cut.qq G) n t T M ω} := by
      ext ω; exact Nat.succ_le_iff
    rw [hs]; exact h'


lemma qq_startAt (Z : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0) (ω : Ω) :
    Cut.qq (startAt t Z) u ω = ∫⁻ r in Icc (t : ℝ) u, ‖Z r.toNNReal ω‖ₑ ^ 2 := by
  classical
  unfold Cut.qq
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun x => ?_
  by_cases h1 : x ∈ Icc (0:ℝ) u
  · rw [indicator_of_mem h1]
    by_cases h2 : x ∈ Icc (t:ℝ) u
    · rw [indicator_of_mem h2]
      have : t ≤ x.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 h2.1)).2 h2.1
      simp [startAt, this]
    · rw [indicator_of_notMem h2]
      have hx : x < t := by
        by_contra h; push Not at h; exact h2 ⟨h, h1.2⟩
      have : ¬ t ≤ x.toNNReal := not_le.2 ((Real.toNNReal_lt_iff_lt_coe h1.1).2 hx)
      simp [startAt, this]
  · rw [indicator_of_notMem h1, indicator_of_notMem (fun h2 => h1 ⟨le_trans t.2 h2.1, h2.2⟩)]

lemma rem_eq (Z : ℝ≥0 → Ω → ℝ) {t T : ℝ≥0} {x : ℝ} (hx : (t : ℝ) ≤ x) (ω : Ω) :
    ∫⁻ r in Icc x T, ‖startAt t Z r.toNNReal ω‖ₑ ^ 2 =
      ∫⁻ r in Icc x T, ‖Z r.toNNReal ω‖ₑ ^ 2 := by
  refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have : t ≤ r.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (le_trans t.2 (le_trans hx hr.1))).2 (le_trans hx hr.1)
  simp [startAt, this]

lemma half_of_markov {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    {Kz : ℝ} (hKz : 0 ≤ Kz) {A' : Set Ω}
    (h : ∫⁻ ω in A', X ω ∂P ≤ ENNReal.ofReal Kz * P A') :
    P (A' ∩ {ω | ENNReal.ofReal (2 * Kz + 1) < X ω}) ≤ 2⁻¹ * P A' := by
  set x := P (A' ∩ {ω | ENNReal.ofReal (2 * Kz + 1) < X ω}) with hxdef
  set y := P A' with hydef
  have h1 : ENNReal.ofReal (2 * Kz + 1) * x ≤ ENNReal.ofReal Kz * y :=
    calc ENNReal.ofReal (2 * Kz + 1) * x
        = ∫⁻ ω in A' ∩ {ω | ENNReal.ofReal (2 * Kz + 1) < X ω}, ENNReal.ofReal (2 * Kz + 1) ∂P :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in A' ∩ {ω | ENNReal.ofReal (2 * Kz + 1) < X ω}, X ω ∂P :=
          setLIntegral_mono hX (fun ω hω => hω.2.le)
      _ ≤ ∫⁻ ω in A', X ω ∂P := lintegral_mono_set inter_subset_left
      _ ≤ _ := h
  have hx : x ≠ ⊤ := measure_ne_top _ _
  have hy : y ≠ ⊤ := measure_ne_top _ _
  have hxy : x ≤ y := measure_mono inter_subset_left
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul hKz, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hxy' : x.toReal ≤ y.toReal := ENNReal.toReal_mono hy hxy
  have hx0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy,
    show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith

/-- For a path whose energy exceeds `a + c`, eventually in `N` the grid count `j` is `< N` and the
energy remaining after the grid point `p_j` exceeds `c`. -/
lemma ev_mem (G : ℝ≥0 → Ω → ℝ) (ω : Ω) {t T : ℝ≥0} (htT : t < T)
    (h0 : ∀ u : ℝ≥0, u < t → G u ω = 0) (a c : ℝ≥0∞)
    (hq : a + c < Cut.qq G T ω) :
    ∀ᶠ N in atTop, Grid.cnt (Cut.qq G) a t T N ω < N ∧
      c < ∫⁻ r in Icc ((Grid.gp t T N (Grid.cnt (Cut.qq G) a t T N ω) : ℝ≥0) : ℝ) T,
        ‖G r.toNNReal ω‖ₑ ^ 2 := by
  classical
  set q := Cut.qq G with hqdef
  set f : ℝ → ℝ≥0∞ := fun x => ‖G x.toNNReal ω‖ₑ ^ 2 with hf
  set U : Set ℝ≥0 := {u | a < q u ω} with hU
  have hTU : T ∈ U := lt_of_le_of_lt le_self_add hq
  have hne : U.Nonempty := ⟨T, hTU⟩
  set τ := sInf U with hτ
  have hτT : τ ≤ T := csInf_le (OrderBot.bddBelow U) hTU
  have hzero : ∀ u : ℝ≥0, u < t → q u ω = 0 := by
    intro u hu
    simp only [hqdef, Cut.qq]
    refine (setLIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)).trans lintegral_zero
    have : x.toNNReal < t := lt_of_le_of_lt (Real.toNNReal_le_iff_le_coe.2 hx.2) hu
    simp [h0 _ this]
  have htτ : t ≤ τ := le_csInf hne (fun u hu => by
    by_contra h; push Not at h
    have h1 := hzero u h
    have h2 : a < q u ω := hu
    rw [h1] at h2; exact absurd h2 (by simp))
  have hqτ : q τ ω ≤ a := by
    by_contra h; push Not at h
    rcases eq_or_ne τ 0 with h0τ | hne0
    · have : q τ ω = 0 := by
        rw [h0τ]
        simp only [hqdef, Cut.qq, NNReal.coe_zero, Icc_self, lintegral_singleton,
          Real.volume_singleton, mul_zero]
      rw [this] at h; exact absurd h (by simp)
    · obtain ⟨s, hs, hqs⟩ := Conv.qq_left G ω (pos_iff_ne_zero.2 hne0) h
      exact absurd (csInf_le (OrderBot.bddBelow U) (show s ∈ U from hqs)) (not_le.2 hs)
  set R : ℝ → ℝ≥0∞ := fun x => ∫⁻ r in Icc x (T:ℝ), f r with hR
  have hsplit : q T ω ≤ q τ ω + R τ := by
    calc q T ω = ∫⁻ x in Icc (0:ℝ) T, f x := rfl
      _ ≤ ∫⁻ x in Icc (0:ℝ) τ ∪ Icc (τ:ℝ) T, f x :=
          lintegral_mono_set (fun x hx => by
            by_cases h : x ≤ τ
            · exact Or.inl ⟨hx.1, h⟩
            · exact Or.inr ⟨le_of_lt (not_le.1 h), hx.2⟩)
      _ ≤ _ := lintegral_union_le _ _ _
  have hRτ : c < R τ := by
    by_contra h; push Not at h
    have := hsplit.trans (add_le_add hqτ h)
    exact absurd hq (not_lt.2 this)
  have hτT' : τ < T := by
    rcases eq_or_lt_of_le hτT with h | h
    · exfalso
      have : R τ = 0 := by
        simp only [hR, h, Icc_self, lintegral_singleton, Real.volume_singleton, mul_zero]
      rw [this] at hRτ; exact absurd hRτ (by simp)
    · exact h
  set d : ℝ := (T:ℝ) - τ with hd
  have hd0 : 0 < d := by rw [hd]; exact sub_pos.2 (by exact_mod_cast hτT')
  set sq : ℕ → ℝ := fun k => (τ:ℝ) + d / (k + 2) with hsq
  have hmono : Monotone (fun k => Icc (sq k) (T:ℝ)) := by
    intro k l hkl
    apply Icc_subset_Icc _ le_rfl
    simp only [hsq]
    have : d / ((l:ℝ) + 2) ≤ d / ((k:ℝ) + 2) :=
      div_le_div_of_nonneg_left hd0.le (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ l + 2))
    linarith
  have hUn : (⋃ k, Icc (sq k) (T:ℝ)) = Ioc (τ:ℝ) T := by
    ext x; simp only [mem_iUnion, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨k, h1, h2⟩
      refine ⟨lt_of_lt_of_le ?_ h1, h2⟩
      simp only [hsq]; have : 0 < d / ((k:ℝ)+2) := by positivity
      linarith
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (d / (x - τ))
      refine ⟨k, ?_, h2⟩
      simp only [hsq]
      have hx : 0 < x - τ := sub_pos.2 h1
      have : d / ((k:ℝ) + 2) ≤ x - τ := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hx] at hk
        nlinarith
      linarith
  have hlim : Tendsto (fun k => R (sq k)) atTop (𝓝 (R τ)) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := volume.withDensity f) hmono
    rw [hUn, withDensity_apply _ measurableSet_Ioc, setLIntegral_congr Ioc_ae_eq_Icc] at h1
    refine h1.congr (fun k => ?_)
    simp only [Function.comp, hR]; rw [withDensity_apply _ measurableSet_Icc]
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds hRτ)).exists
  set r' : ℝ≥0 := (sq k).toNNReal with hr'
  have hsq0 : 0 ≤ sq k := by simp only [hsq]; positivity
  have hr'c : (r' : ℝ) = sq k := Real.coe_toNNReal _ hsq0
  have hτr' : τ < r' := by
    rw [← NNReal.coe_lt_coe, hr'c]; simp only [hsq]
    have : 0 < d / ((k:ℝ)+2) := by positivity
    linarith
  have hr'T : r' ≤ T := by
    rw [← NNReal.coe_le_coe, hr'c]; simp only [hsq]
    have : d / ((k:ℝ)+2) ≤ d :=
      div_le_self hd0.le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    linarith
  have hRr' : c < R r' := by rw [hr'c]; exact hk
  have hqr' : a < q r' ω := by
    obtain ⟨u, huU, hu⟩ := exists_lt_of_csInf_lt hne hτr'
    exact lt_of_lt_of_le huU (Cut.qq_mono G ω hu.le)
  have hconv := Grid.tau_conv (n := a) (Cut.qq_mono G) htT ω (lt_of_le_of_lt htτ hτr') hr'T
    (fun h => Conv.qq_left G ω (n := a) (lt_of_le_of_lt bot_le hτr') h)
  filter_upwards [hconv, eventually_ge_atTop 1] with N hN hN1
  have hlt : Grid.tau q a t T N ω < r' := by
    by_contra h; push Not at h
    exact absurd (hN.1 h) (not_le.2 hqr')
  refine ⟨?_, ?_⟩
  · rcases lt_or_eq_of_le (Grid.cnt_le (q := q) (n := a) (t := t) (T := T) (N := N) ω) with h | h
    · exact h
    · exfalso
      have : Grid.tau q a t T N ω = T := by
        simp only [Grid.tau, h]; exact Grid.gp_last (by omega) htT.le
      rw [this] at hlt; exact absurd hr'T (not_le.2 hlt)
  · refine lt_of_lt_of_le hRr' (lintegral_mono_set (Icc_subset_Icc ?_ le_rfl))
    exact NNReal.coe_le_coe.2 hlt.le

/-- Good-λ inequality for the energy of a BMO process under the Girsanov measure of a BMO
exponential: with `c = 2K_Z + 1` and `θ = (1-e^{-K_β-1})/(1-e^{-K_β-2})`,
`Q(E > a + c) ≤ θ Q(E > a)`. -/
theorem good_lambda (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (β I Z : ℝ≥0 → Ω → ℝ)
    (Kb Kz : ℝ) (hKb : 0 ≤ Kb) (hKz : 0 ≤ Kz)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kb * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hZp : IsStronglyProgressive (S.filt t) (startAt t Z)) (a : ℝ≥0∞) :
    ENNReal.ofReal (1 - Real.exp (-Kb - 2)) * ∫⁻ ω in {ω | a + ENNReal.ofReal (2 * Kz + 1) <
        ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2}, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P ≤
    ENNReal.ofReal (1 - Real.exp (-Kb - 1)) * ∫⁻ ω in {ω | a <
        ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2}, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P := by
  classical
  have := S.isProb
  set P := S.P with hP
  set G := startAt t Z with hG
  set c := ENNReal.ofReal (2 * Kz + 1) with hc
  set c1 := ENNReal.ofReal (1 - Real.exp (-Kb - 2)) with hc1
  set c2 := ENNReal.ofReal (1 - Real.exp (-Kb - 1)) with hc2
  set Zd : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) with hZd
  set E : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 with hE
  have hEm : Measurable E := K2h.rem_meas hZp le_rfl
  have hFm : MeasurableSet {ω | a + c < E ω} := measurableSet_lt measurable_const hEm
  have hF'm : MeasurableSet {ω | a < E ω} := measurableSet_lt measurable_const hEm
  set ν := P.withDensity Zd with hν
  suffices key : c1 * ν {ω | a + c < E ω} ≤ c2 * ν {ω | a < E ω} by
    rwa [withDensity_apply _ hFm, withDensity_apply _ hF'm] at key
  rcases eq_or_lt_of_le ht with htT | htT
  · have hF : {ω | a + c < E ω} = ∅ := by
      ext ω
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt, hE, htT, Icc_self,
        lintegral_singleton, Real.volume_singleton, mul_zero]
      exact bot_le
    rw [hF, measure_empty, mul_zero]; exact bot_le
  have hEq : ∀ ω, E ω = Cut.qq G T ω := fun ω => (qq_startAt Z t T ω).symm
  set EN : ℕ → Set Ω := fun N => ⋃ j ∈ Finset.range N,
    {ω | Grid.cnt (Cut.qq G) a t T N ω = j} ∩
      {ω | c < ∫⁻ r in Icc ((Grid.gp t T N j : ℝ≥0) : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2} with hEN
  have hN : ∀ N : ℕ, c1 * ν (EN N) ≤ c2 * ν {ω | a < E ω} := by
    intro N
    set Aj : ℕ → Set Ω := fun j => {ω | Grid.cnt (Cut.qq G) a t T N ω = j} with hAj
    set Bj : ℕ → Set Ω := fun j =>
      {ω | c < ∫⁻ r in Icc ((Grid.gp t T N j : ℝ≥0) : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2} with hBj
    have hAm : ∀ j, MeasurableSet[S.filt t (Grid.gp t T N j)] (Aj j) := fun j =>
      cnt_eq_meas S ht hZp a N j
    have hAm' : ∀ j, MeasurableSet (Aj j) := fun j => (S.filt t).le _ _ (hAm j)
    have hgp : ∀ j, ((t : ℝ≥0) : ℝ) ≤ ((Grid.gp t T N j : ℝ≥0) : ℝ) := fun j =>
      NNReal.coe_le_coe.2 (Grid.le_gp j)
    have hBm : ∀ j, MeasurableSet (Bj j) := fun j =>
      measurableSet_lt measurable_const (K2h.rem_meas hZp (hgp j))
    have hterm : ∀ j ∈ Finset.range N, c1 * ν (Aj j ∩ Bj j) ≤ c2 * ν (Aj j) := by
      intro j hj
      have hjN : j ≤ N := (Finset.mem_range.1 hj).le
      have hs1 : t ≤ Grid.gp t T N j := Grid.le_gp j
      have hs2 : Grid.gp t T N j ≤ T := Grid.gp_le ht hjN
      have hB : ∀ A' : Set Ω, MeasurableSet[S.filt t (Grid.gp t T N j)] A' →
          P (A' ∩ Bj j) ≤ 2⁻¹ * P A' := fun A' hA' =>
        half_of_markov (K2h.rem_meas hZp (hgp j)) hKz (hZ _ hs1 hs2 A' hA')
      have h1 := DynPrincipalAgent.HJB.exp_bmo_ainf S t T ht β I Kb hKb hβ hI _ hs1 hs2
        (Aj j) (hAm j) (Bj j) (hBm j) hB
      have h2 := DynPrincipalAgent.HJB.exp_bmo_mart S t T ht β I Kb hβ hI _ hs1 hs2 (Aj j) (hAm j)
      rw [← h2] at h1
      rw [hν, withDensity_apply _ ((hAm' j).inter (hBm j)), withDensity_apply _ (hAm' j)]
      exact h1
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) Aj := by
      intro i _ j _ hij
      exact Set.disjoint_left.2 fun ω h1 h2 => hij ((show _ = i from h1).symm.trans h2)
    have hsub : (⋃ j ∈ Finset.range N, Aj j) ⊆ {ω | a < E ω} := by
      intro ω hω
      simp only [mem_iUnion] at hω
      obtain ⟨j, hj, hωj⟩ := hω
      have hjN := Finset.mem_range.1 hj
      have hc : ¬ j < Grid.cnt (Cut.qq G) a t T N ω := by
        rw [show Grid.cnt (Cut.qq G) a t T N ω = j from hωj]; exact lt_irrefl j
      rw [Grid.cnt_spec (Cut.qq_mono G) ht ω j] at hc
      have hlt : a < Cut.qq G (Grid.gp t T N j) ω := not_le.1 fun h => hc ⟨hjN, h⟩
      show a < E ω
      rw [hEq]
      exact lt_of_lt_of_le hlt (Cut.qq_mono G ω (Grid.gp_le ht hjN.le))
    calc c1 * ν (EN N) ≤ c1 * ∑ j ∈ Finset.range N, ν (Aj j ∩ Bj j) := by
          gcongr; exact measure_biUnion_finset_le _ _
      _ = ∑ j ∈ Finset.range N, c1 * ν (Aj j ∩ Bj j) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range N, c2 * ν (Aj j) := Finset.sum_le_sum hterm
      _ = c2 * ν (⋃ j ∈ Finset.range N, Aj j) := by
          rw [measure_biUnion_finset hdisj (fun j _ => hAm' j), Finset.mul_sum]
      _ ≤ c2 * ν {ω | a < E ω} := by gcongr
  have hEv : ∀ ω, a + c < E ω → ∀ᶠ N in atTop, ω ∈ EN N := by
    intro ω hω
    have h0 : ∀ u : ℝ≥0, u < t → G u ω = 0 := fun u hu => by
      simp [hG, startAt, not_le.2 hu]
    filter_upwards [ev_mem G ω htT h0 a c (by rw [← hEq]; exact hω)] with N hN
    refine mem_iUnion₂.2 ⟨_, Finset.mem_range.2 hN.1, rfl, ?_⟩
    show c < _
    rw [← rem_eq Z (NNReal.coe_le_coe.2 (Grid.le_gp _)) ω]
    exact hN.2
  set D : ℕ → Set Ω := fun N => ⋂ M, ⋂ (_ : N ≤ M), EN M with hD
  have hDmono : Monotone D := fun N N' h ω hω =>
    mem_iInter₂.2 fun M hM => mem_iInter₂.1 hω M (le_trans h hM)
  have hFsub : {ω | a + c < E ω} ⊆ ⋃ N, D N := fun ω hω => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hEv ω hω)
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun M hM => hN M hM⟩
  have hDE : ∀ N, D N ⊆ EN N := fun N ω hω => mem_iInter₂.1 hω N le_rfl
  calc c1 * ν {ω | a + c < E ω} ≤ c1 * ν (⋃ N, D N) := by gcongr
    _ = c1 * ⨆ N, ν (D N) := by rw [hDmono.measure_iUnion]
    _ = ⨆ N, c1 * ν (D N) := ENNReal.mul_iSup _ _
    _ ≤ c2 * ν {ω | a < E ω} := iSup_le fun N =>
        (mul_le_mul_right (measure_mono (hDE N)) _).trans (hN N)

end K2d
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (β I Z : ℝ≥0 → Ω → ℝ) (Kb Kz : ℝ) (hKb : 0 ≤ Kb) (hKz : 0 ≤ Kz)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kb * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hZp : IsStronglyProgressive (S.filt t) (startAt t Z)) (a : ℝ≥0∞) :
    ENNReal.ofReal (1 - Real.exp (-Kb - 2)) * ∫⁻ ω in {ω | a + ENNReal.ofReal (2 * Kz + 1) <
        ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2}, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P ≤
    ENNReal.ofReal (1 - Real.exp (-Kb - 1)) * ∫⁻ ω in {ω | a <
        ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2}, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P :=
  DynPrincipalAgent.HJB.K2d.good_lambda S t T ht β I Z Kb Kz hKb hKz hβ hI hZ hZp a
