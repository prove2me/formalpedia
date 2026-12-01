-- Prove2me | solution 1 for DynPrincipalAgent.HJB.exp_bmo_ainf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:32:23.799852+00:00
-- url     : https://prove2.me/submissions/fa3b27d1-6324-40ce-a137-a5b97fca550d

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
import Theorems.hex_20.hex_5b.Thm_Peng1990_SMP_ito_condExp_increment
import Theorems.hex_cb.hex_aa.Thm_DynPrincipalAgent_HJB_exp_bmo_cond_unit_mean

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
namespace K2b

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

/-- The `A_∞` (reverse Jensen) estimate for a BMO stochastic exponential at a deterministic time:
if `P(B | 𝓕ₛ) ≤ 1/2`, then the exponential puts at most a fixed fraction `θ < 1` of its mass
on `B`. Here `η = e^{-K-1}` and `θ = (1-η)/(1-η/e)`. -/
theorem ainf (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (β I : ℝ≥0 → Ω → ℝ) (K : ℝ) (hK0 : 0 ≤ K)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[S.filt t s] A)
    (B : Set Ω) (hBm : MeasurableSet B)
    (hB : ∀ A' : Set Ω, MeasurableSet[S.filt t s] A' → S.P (A' ∩ B) ≤ 2⁻¹ * S.P A') :
    ENNReal.ofReal (1 - Real.exp (-K - 2)) * ∫⁻ ω in A ∩ B, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P ≤
    ENNReal.ofReal (1 - Real.exp (-K - 1)) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I s ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2)) ∂S.P := by
  have := S.isProb
  set P := S.P with hP
  set 𝓕 := S.filt t with h𝓕
  set G := startAt t β with hGdef
  have hGp : IsStronglyProgressive 𝓕 G := hI.1.1
  have hIa : StronglyAdapted 𝓕 I := hI.2.1
  have hB' := ZeroJ.stdBrownian S
  have hI' : IsItoIntegral (brownianFiltration hB') S.P T
      (fun s ω => (fun s ω (_ : Fin 1) => S.B s ω) s ω 0) G I :=
    ZeroJ.isItoIntegral_mono (fun u => ZeroJ.filt_le S t u) hI
  have hIint : ∀ u ≤ T, Integrable (I u) P := fun u hu =>
    (Peng1990.SMP.ito_memLp (j := 0) hB' hI' hu).integrable one_le_two
  have hA' : MeasurableSet A := (𝓕.le s) _ hA
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hsT' : (s : ℝ) ≤ T := by exact_mod_cast hsT
  -- notation
  set X2 : Ω → ℝ≥0∞ := fun ω => ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 with hX2
  have hX2m : Measurable X2 := rem_meas hGp hts'
  set Es : Ω → ℝ := fun ω => ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2 with hEs
  set E2 : Ω → ℝ := fun ω => ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2 with hE2
  set Ys : Ω → ℝ := fun ω => I s ω - I t ω - (1 / 2) * Es ω with hYs
  set D : Ω → ℝ := fun ω => I T ω - I s ω with hD
  set L : Ω → ℝ := fun ω => D ω - (1 / 2) * E2 ω with hL
  have hEsm : StronglyMeasurable[𝓕 s] Es := by
    have hE := Conv.energy_meas hGp t s
    have heq : (fun ω => ∫ r in Icc (t : ℝ) s, (G r.toNNReal ω) ^ 2) = Es := by
      funext ω
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr.1)).2 hr.1
      simp [hGdef, startAt, this]
    rwa [heq] at hE
  have hYsm : Measurable[𝓕 s] Ys :=
    (((hIa s).measurable.sub ((hIa t).measurable.mono (𝓕.mono hts) le_rfl)).sub
      (measurable_const.mul hEsm.measurable))
  have hDint : Integrable D P := (hIint T le_rfl).sub (hIint s hsT)
  have hE2eq : ∀ ω, E2 ω = (X2 ω).toReal := fun ω => int_eq_toReal hGp hts' ω
  have hX2fin : ∫⁻ ω, X2 ω ∂P ≠ ⊤ := by
    have h0 := hβ s hts hsT univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h0
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h0
  have hE2int : Integrable E2 P := by
    rw [show E2 = fun ω => (X2 ω).toReal from funext hE2eq]
    exact integrable_toReal_of_lintegral_ne_top hX2m.aemeasurable hX2fin
  have hE2nn : ∀ ω, 0 ≤ E2 ω := fun ω => by rw [hE2eq]; exact ENNReal.toReal_nonneg
  have hLint : Integrable L P := hDint.sub (hE2int.const_mul _)
  have hIm : ∀ u, Measurable (I u) := fun u => ((hIa u).mono (𝓕.le u)).measurable
  have hE2m : Measurable E2 := by
    rw [show E2 = fun ω => (X2 ω).toReal from funext hE2eq]; exact hX2m.ennreal_toReal
  have hLm : Measurable L := ((hIm T).sub (hIm s)).sub (measurable_const.mul hE2m)
  -- the conditional unit mean
  have hcum : ∀ A', MeasurableSet[𝓕 s] A' →
      ∫⁻ ω in A', ENNReal.ofReal (Real.exp (L ω)) ∂P = P A' := fun A' hA' =>
    DynPrincipalAgent.HJB.exp_bmo_cond_unit_mean S t T ht β I K hβ hI s hts hsT A' hA'
  set η : ℝ := Real.exp (-K - 1) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hηe : Real.exp (-K - 2) = η / Real.exp 1 := by
    rw [hη, ← Real.exp_sub]; ring_nf
  have hη1 : η ≤ 1 := by
    rw [hη, Real.exp_le_one_iff]; linarith
  have hηe1 : η / Real.exp 1 ≤ 1 := by
    rw [div_le_one (Real.exp_pos 1)]
    exact hη1.trans (by linarith [Real.add_one_le_exp (1:ℝ)])
  have hρint : Integrable (fun ω => Real.exp (L ω)) P := by
    refine ⟨(Real.measurable_exp.comp hLm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    have := hcum univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rw [this]; exact measure_lt_top _ _
  -- the energy splits at `s`
  have hsplit : ∀ᵐ ω ∂P, ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2 = Es ω + E2 ω := by
    filter_upwards [Conv.energy_ae_fin hI.1] with ω hω
    have hint0 := Conv.integrableOn_sq hGp T (a := (t : ℝ)) t.2 ω hω
    have hint : IntegrableOn (fun r : ℝ => (β r.toNNReal ω) ^ 2) (Icc (t : ℝ) T) := by
      refine hint0.congr_fun (fun r hr => ?_) measurableSet_Icc
      have : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (le_trans t.2 hr.1)).2 hr.1
      simp [hGdef, startAt, this]
    have hdisj : AEDisjoint volume (Icc (t : ℝ) s) (Icc (s : ℝ) T) := by
      refine measure_mono_null (fun x hx => ?_) (measure_singleton (s : ℝ))
      exact mem_singleton_iff.2 (le_antisymm hx.1.2 hx.2.1)
    rw [← Icc_union_Icc_eq_Icc hts' hsT', integral_union_ae hdisj
      measurableSet_Icc.nullMeasurableSet (hint.mono_set (Icc_subset_Icc le_rfl hsT'))
      (hint.mono_set (Icc_subset_Icc hts' le_rfl))]
  have hn : ∀ n : ℕ, ENNReal.ofReal (1 - η / Real.exp 1) *
      ∫⁻ ω in A ∩ B, ENNReal.ofReal (min (Real.exp (Ys ω)) n * Real.exp (L ω)) ∂P ≤
      ENNReal.ofReal (1 - η) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Ys ω)) ∂P := by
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
    set b : Ω → ℝ := B.indicator (fun _ => 1) with hbdef
    have hb0 : ∀ ω, 0 ≤ b ω := fun ω => by
      simp only [hbdef, indicator]; split_ifs <;> norm_num
    have hb1 : ∀ ω, b ω ≤ 1 := fun ω => by
      simp only [hbdef, indicator]; split_ifs <;> norm_num
    have hbm : Measurable b := measurable_const.indicator hBm
    set Wb : Ω → ℝ := fun ω => W ω * b ω with hWbdef
    have hWbb : ∀ᵐ ω ∂P, ‖Wb ω‖ ≤ n := ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 ω) (hb0 ω))]
      exact (mul_le_of_le_one_right (hW0 ω) (hb1 ω)).trans (hWn ω)
    have hWbae : AEStronglyMeasurable Wb P := hWae.mul hbm.aestronglyMeasurable
    have hWbint : Integrable Wb P := Integrable.of_bound hWbae n hWbb
    have hWDi : Integrable (fun ω => W ω * D ω) P := hDint.bdd_mul hWae hWb
    have hWEi : Integrable (fun ω => W ω * E2 ω) P := hE2int.bdd_mul hWae hWb
    have hWρi : Integrable (fun ω => W ω * Real.exp (L ω)) P := hρint.bdd_mul hWae hWb
    have hWbρi : Integrable (fun ω => Wb ω * Real.exp (L ω)) P := hρint.bdd_mul hWbae hWbb
    -- (F1) the martingale term vanishes
    have hWD : ∫ ω, W ω * D ω ∂P = 0 := by
      have hce := Peng1990.SMP.ito_condExp_increment (j := 0) hB' hI' hsT le_rfl
      have hpull := condExp_stronglyMeasurable_mul_of_bound ((brownianFiltration hB').le s)
        (hWsm.mono (ZeroJ.filt_le S t s)) hDint (n : ℝ) hWb
      calc ∫ ω, W ω * D ω ∂P = ∫ ω, (P[W * D | brownianFiltration hB' s]) ω ∂P :=
            (integral_condExp _).symm
        _ = ∫ ω, (W * P[D | brownianFiltration hB' s]) ω ∂P := integral_congr_ae hpull
        _ = ∫ _ : Ω, (0 : ℝ) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [hce] with ω hω
            simp only [Pi.mul_apply, hD]
            rw [hω]; simp
        _ = 0 := integral_zero _ _
    -- (F2) the BMO term
    have hWE : ∫ ω, W ω * E2 ω ∂P ≤ K * ∫ ω, W ω ∂P := by
      have hmult := mult_of_set hX2m (𝓕.le s) (hβ s hts hsT)
        (g := fun ω => ENNReal.ofReal (W ω)) (ENNReal.measurable_ofReal.comp hWm)
      have h1 : ENNReal.ofReal (∫ ω, W ω * E2 ω ∂P) ≤ ENNReal.ofReal (K * ∫ ω, W ω ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hWEi (ae_of_all _ fun ω =>
          mul_nonneg (hW0 ω) (hE2nn ω)), ENNReal.ofReal_mul hK0,
          ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hW0)]
        refine le_trans (lintegral_mono fun ω => ?_) hmult
        rw [ENNReal.ofReal_mul (hW0 ω), hE2eq]
        exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 (integral_nonneg hW0))).1 h1
    -- (F3) the small set
    have hWB : ∫ ω, Wb ω ∂P ≤ (1 / 2) * ∫ ω, W ω ∂P := by
      have hY : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hBm
      have hmult := mult_of_set hY (𝓕.le s) (c := 2⁻¹) (fun A' hA' => by
          rw [lintegral_indicator_const hBm, one_mul, Measure.restrict_apply hBm, inter_comm]
          exact hB A' hA')
        (g := fun ω => ENNReal.ofReal (W ω)) (ENNReal.measurable_ofReal.comp hWm)
      have h1 : ENNReal.ofReal (∫ ω, Wb ω ∂P) ≤ ENNReal.ofReal ((1 / 2) * ∫ ω, W ω ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hWbint (ae_of_all _ fun ω =>
          mul_nonneg (hW0 ω) (hb0 ω)), ENNReal.ofReal_mul (by norm_num),
          ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hW0)]
        refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (le_trans hmult (le_of_eq ?_))
        · simp only [hWbdef, hbdef, indicator]
          split_ifs <;> simp
        · congr 1; rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg hW0))).1 h1
    -- (F4) the supermartingale bound
    have hWρ : ∫ ω, W ω * Real.exp (L ω) ∂P ≤ ∫ ω, W ω ∂P := by
      have hY : Measurable (fun ω => ENNReal.ofReal (Real.exp (L ω))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hLm)
      have hmult := mult_of_set hY (𝓕.le s) (c := 1) (fun A' hA' => by
          rw [hcum A' hA', one_mul])
        (g := fun ω => ENNReal.ofReal (W ω)) (ENNReal.measurable_ofReal.comp hWm)
      have h1 : ENNReal.ofReal (∫ ω, W ω * Real.exp (L ω) ∂P) ≤ ENNReal.ofReal (∫ ω, W ω ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hWρi (ae_of_all _ fun ω =>
          mul_nonneg (hW0 ω) (Real.exp_pos _).le),
          ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hW0)]
        refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (le_trans hmult (le_of_eq (one_mul _)))
        rw [ENNReal.ofReal_mul (hW0 ω)]
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hW0)).1 h1
    -- the pointwise inequality
    have hpt : ∀ ω, (1 - η / Real.exp 1) * (Wb ω * Real.exp (L ω)) +
        η * (K + 2) * (W ω - Wb ω) + η * (W ω * D ω - (1 / 2) * (W ω * E2 ω)) ≤
        W ω * Real.exp (L ω) := by
      intro ω
      have hLω : D ω - (1 / 2) * E2 ω = L ω := rfl
      by_cases hω : ω ∈ B
      · have hbω : b ω = 1 := by simp [hbdef, hω]
        simp only [hWbdef, hbω, mul_one, sub_self, mul_zero, add_zero]
        have h1 : L ω ≤ Real.exp (L ω) / Real.exp 1 := by
          rw [← Real.exp_sub]; linarith [Real.add_one_le_exp (L ω - 1)]
        have h2 : W ω * D ω - (1 / 2) * (W ω * E2 ω) = W ω * L ω := by rw [← hLω]; ring
        rw [h2]
        have h3 : η * (W ω * L ω) ≤ η * (W ω * (Real.exp (L ω) / Real.exp 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hW0 ω)) hη0.le
        have h4 : η * (W ω * (Real.exp (L ω) / Real.exp 1)) =
            η / Real.exp 1 * (W ω * Real.exp (L ω)) := by ring
        linarith
      · have hbω : b ω = 0 := by simp [hbdef, hω]
        simp only [hWbdef, hbω, mul_zero, zero_mul, sub_zero]
        have h1 : η * (L ω + K + 2) ≤ Real.exp (L ω) := by
          have := Real.add_one_le_exp (L ω + K + 1)
          have he : Real.exp (L ω) = η * Real.exp (L ω + K + 1) := by
            rw [hη, ← Real.exp_add]; ring_nf
          rw [he]
          exact mul_le_mul_of_nonneg_left (by linarith) hη0.le
        have h2 : W ω * D ω - (1 / 2) * (W ω * E2 ω) = W ω * L ω := by rw [← hLω]; ring
        rw [h2]
        have h3 := mul_le_mul_of_nonneg_left h1 (hW0 ω)
        nlinarith [hW0 ω]
    -- integrate
    have hI1 : Integrable (fun ω => (1 - η / Real.exp 1) * (Wb ω * Real.exp (L ω))) P :=
      hWbρi.const_mul _
    have hI2 : Integrable (fun ω => η * (K + 2) * (W ω - Wb ω)) P :=
      (hWint.sub hWbint).const_mul _
    have hI3 : Integrable (fun ω => η * (W ω * D ω - (1 / 2) * (W ω * E2 ω))) P :=
      (hWDi.sub (hWEi.const_mul _)).const_mul _
    have hmain : ∫ ω, ((1 - η / Real.exp 1) * (Wb ω * Real.exp (L ω)) +
        η * (K + 2) * (W ω - Wb ω) + η * (W ω * D ω - (1 / 2) * (W ω * E2 ω))) ∂P ≤
        ∫ ω, W ω * Real.exp (L ω) ∂P := integral_mono ((hI1.add hI2).add hI3) hWρi hpt
    rw [integral_add (f := fun ω => (1 - η / Real.exp 1) * (Wb ω * Real.exp (L ω)) +
        η * (K + 2) * (W ω - Wb ω))
        (g := fun ω => η * (W ω * D ω - (1 / 2) * (W ω * E2 ω))) (hI1.add hI2) hI3,
      integral_add (f := fun ω => (1 - η / Real.exp 1) * (Wb ω * Real.exp (L ω)))
        (g := fun ω => η * (K + 2) * (W ω - Wb ω)) hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (f := W) (g := Wb) hWint hWbint,
      integral_sub (f := fun ω => W ω * D ω) (g := fun ω => (1 / 2) * (W ω * E2 ω)) hWDi
        (hWEi.const_mul _), integral_const_mul, hWD] at hmain
    set X := ∫ ω, Wb ω * Real.exp (L ω) ∂P with hX
    have hWnn : 0 ≤ ∫ ω, W ω ∂P := integral_nonneg hW0
    have hc1 : η * (K + 2) * ((1 / 2) * ∫ ω, W ω ∂P) ≤
        η * (K + 2) * ((∫ ω, W ω ∂P) - ∫ ω, Wb ω ∂P) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hc2 : η * ((1 / 2) * ∫ ω, W ω * E2 ω ∂P) ≤ η * ((1 / 2) * (K * ∫ ω, W ω ∂P)) :=
      mul_le_mul_of_nonneg_left (by linarith) hη0.le
    have hfin : (1 - η / Real.exp 1) * X ≤ (1 - η) * ∫ ω, W ω ∂P := by nlinarith
    -- back to lintegrals
    have hXl : ENNReal.ofReal X = ∫⁻ ω in A ∩ B,
        ENNReal.ofReal (min (Real.exp (Ys ω)) n * Real.exp (L ω)) ∂P := by
      rw [hX, ofReal_integral_eq_lintegral_ofReal hWbρi (ae_of_all _ fun ω =>
        mul_nonneg (mul_nonneg (hW0 ω) (hb0 ω)) (Real.exp_pos _).le),
        ← lintegral_indicator (hA'.inter hBm)]
      congr 1; funext ω
      by_cases h1 : ω ∈ A
      · by_cases h2 : ω ∈ B
        · rw [indicator_of_mem (show ω ∈ A ∩ B from ⟨h1, h2⟩)]
          simp [hWbdef, hW, hbdef, indicator_of_mem h1, indicator_of_mem h2]
        · rw [indicator_of_notMem (show ω ∉ A ∩ B from fun h => h2 h.2)]
          simp [hWbdef, hW, hbdef, indicator_of_notMem h2]
      · rw [indicator_of_notMem (show ω ∉ A ∩ B from fun h => h1 h.1)]
        simp [hWbdef, hW, indicator_of_notMem h1]
    have hWl : ENNReal.ofReal (∫ ω, W ω ∂P) ≤
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Ys ω)) ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hW0),
        ← lintegral_indicator hA']
      refine lintegral_mono fun ω => ?_
      by_cases h1 : ω ∈ A
      · rw [indicator_of_mem h1]; simp only [hW, indicator_of_mem h1]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      · rw [indicator_of_notMem h1]; simp [hW, indicator_of_notMem h1]
    have hXnn : 0 ≤ X := integral_nonneg fun ω =>
      mul_nonneg (mul_nonneg (hW0 ω) (hb0 ω)) (Real.exp_pos _).le
    calc ENNReal.ofReal (1 - η / Real.exp 1) *
          ∫⁻ ω in A ∩ B, ENNReal.ofReal (min (Real.exp (Ys ω)) n * Real.exp (L ω)) ∂P
        = ENNReal.ofReal ((1 - η / Real.exp 1) * X) := by
          rw [← hXl, ENNReal.ofReal_mul (by linarith)]
      _ ≤ ENNReal.ofReal ((1 - η) * ∫ ω, W ω ∂P) := ENNReal.ofReal_le_ofReal hfin
      _ = ENNReal.ofReal (1 - η) * ENNReal.ofReal (∫ ω, W ω ∂P) :=
          ENNReal.ofReal_mul (by linarith)
      _ ≤ ENNReal.ofReal (1 - η) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Ys ω)) ∂P := by
          gcongr
  -- monotone limit
  have hmono : ∫⁻ ω in A ∩ B, ENNReal.ofReal (Real.exp (Ys ω) * Real.exp (L ω)) ∂P =
      ⨆ n : ℕ, ∫⁻ ω in A ∩ B, ENNReal.ofReal (min (Real.exp (Ys ω)) n * Real.exp (L ω)) ∂P := by
    rw [← lintegral_iSup (f := fun (n : ℕ) ω =>
        ENNReal.ofReal (min (Real.exp (Ys ω)) n * Real.exp (L ω)))
      (fun n => ENNReal.measurable_ofReal.comp
        (((Real.measurable_exp.comp (hYsm.mono (𝓕.le s) le_rfl)).min measurable_const).mul
          (Real.measurable_exp.comp hLm)))
      (fun n m hnm ω => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min le_rfl (Nat.cast_le.mpr hnm)) (Real.exp_pos _).le))]
    congr 1; funext ω
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le))
    obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp (Ys ω))
    exact le_iSup_of_le n (le_of_eq (by rw [min_eq_left hn]))
  have hZT : ∫⁻ ω in A ∩ B, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂P =
      ∫⁻ ω in A ∩ B, ENNReal.ofReal (Real.exp (Ys ω) * Real.exp (L ω)) ∂P := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hsplit] with ω hω
    rw [hω, ← Real.exp_add]
    congr 2
    simp only [hYs, hL, hD]; ring
  rw [hZT, hmono, ENNReal.mul_iSup, hηe]
  exact iSup_le hn

end K2b
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (β I : ℝ≥0 → Ω → ℝ) (K : ℝ) (hK0 : 0 ≤ K)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[S.filt t s] A)
    (B : Set Ω) (hBm : MeasurableSet B)
    (hB : ∀ A' : Set Ω, MeasurableSet[S.filt t s] A' → S.P (A' ∩ B) ≤ 2⁻¹ * S.P A') :
    ENNReal.ofReal (1 - Real.exp (-K - 2)) * ∫⁻ ω in A ∩ B, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P ≤
    ENNReal.ofReal (1 - Real.exp (-K - 1)) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I s ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2)) ∂S.P :=
  DynPrincipalAgent.HJB.K2b.ainf S t T ht β I K hK0 hβ hI s hts hsT A hA B hBm hB
