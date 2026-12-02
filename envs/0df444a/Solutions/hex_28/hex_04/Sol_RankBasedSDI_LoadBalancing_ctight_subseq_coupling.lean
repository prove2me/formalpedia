-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.ctight_subseq_coupling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:13:12.649762+00:00
-- url     : https://prove2.me/submissions/a2db2517-e3b8-425a-8e7a-4adec022c545

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_0a.hex_e5.Thm_EthierKurtz_cadlag_subsequence_coupling
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_ct
open RankBasedSDI.LoadBalancing BellWilliams2001.ThresholdPolicy

variable {m : ℕ}

theorem eucl_le_l1 (x : Fin m → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) i‖ ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
      (fun i _ => abs_nonneg _)
    simpa [Real.norm_eq_abs] using this
  calc √(∑ i, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) i‖ ^ 2)
      ≤ √((∑ i, |x i|) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ∑ i, |x i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)

theorem coord_le_eucl (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : |WithLp.ofLp x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

/-- Dyadic times `j / 2ᵏ`. -/
noncomputable def dy (k j : ℕ) : ℝ≥0 := ⟨(j : ℝ) / 2 ^ k, by positivity⟩

/-- The dyadic upper approximation `⌈t 2ᵏ⌉ / 2ᵏ` of `t`. -/
noncomputable def qk (k : ℕ) (t : ℝ≥0) : ℝ≥0 := dy k ⌈(t : ℝ) * 2 ^ k⌉₊

theorem qk_ge (k : ℕ) (t : ℝ≥0) : (t : ℝ) ≤ qk k t := by
  show (t : ℝ) ≤ (⌈(t : ℝ) * 2 ^ k⌉₊ : ℝ) / 2 ^ k
  rw [le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

theorem qk_le (k : ℕ) (t : ℝ≥0) : (qk k t : ℝ) ≤ t + 1 / 2 ^ k := by
  show (⌈(t : ℝ) * 2 ^ k⌉₊ : ℝ) / 2 ^ k ≤ t + 1 / 2 ^ k
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem qk_tendsto (t : ℝ≥0) :
    Tendsto (fun k => (qk k t : ℝ)) atTop (𝓝[≥] (t : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => qk_ge k t⟩
  have h2 : Tendsto (fun k : ℕ => (t : ℝ) + 1 / 2 ^ k) atTop (𝓝 ((t : ℝ) + 0)) := by
    refine tendsto_const_nhds.add ?_
    simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (qk_ge · t) (qk_le · t)

/-- From real-time càdlàg coordinates to an `ℝ≥0`-indexed càdlàg Euclidean path. -/
theorem path_cadlag {f : ℝ → Fin m → ℝ} (hf : ∀ i, IsCadlag (fun t => f t i)) :
    (∀ t : ℝ≥0, ContinuousWithinAt
      (fun s : ℝ≥0 => (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin m))) (Ici t) t) ∧
    ∀ t : ℝ≥0, 0 < t → ∃ a : EuclideanSpace ℝ (Fin m),
      Tendsto (fun s : ℝ≥0 => (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin m))) (𝓝[<] t) (𝓝 a) := by
  have hT : Continuous (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    PiLp.continuous_toLp 2 _
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · have hc : ContinuousWithinAt (fun s : ℝ≥0 => f s) (Ici t) t :=
      continuousWithinAt_pi.2 fun i => ((hf i).1 t t.2).comp
        NNReal.continuous_coe.continuousWithinAt (fun s hs => (NNReal.coe_le_coe.2 hs))
    exact hT.continuousAt.comp_continuousWithinAt hc
  · have ht' : (0 : ℝ) < t := ht
    choose l hl using fun i => (hf i).2 t ht'
    have htc : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝[<] t) (𝓝[<] (t : ℝ)) :=
      NNReal.continuous_coe.continuousWithinAt.tendsto_nhdsWithin
        (fun s hs => NNReal.coe_lt_coe.2 hs)
    refine ⟨WithLp.toLp 2 l, (hT.tendsto _).comp (tendsto_pi_nhds.2 fun i => (hl i).comp htc)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}


variable (Z : ℕ → Ω → ℝ → Fin m → ℝ)

/-- Measurable representatives at the dyadic times. -/
noncomputable def gq (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n k j : ℕ) :
    Ω → Fin m → ℝ :=
  (hmeas n (dy k j)).mk _

def Bad (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ) : Set Ω :=
  {ω | ¬ ((∀ i, IsCadlag (fun t => Z n ω t i)) ∧ ∀ k j, Z n ω (dy k j) = gq Z hmeas n k j ω)}

def Gd (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ) : Set Ω :=
  (toMeasurable P (Bad Z hmeas n))ᶜ

/-- The measurable càdlàg version. -/
noncomputable def Zv (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  (Gd Z hmeas n).indicator (fun ω => (WithLp.toLp 2 (Z n ω t) : EuclideanSpace ℝ (Fin m))) ω

variable {Z}

theorem Gd_meas (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ) :
    MeasurableSet (Gd Z hmeas n) :=
  (measurableSet_toMeasurable _ _).compl

theorem Gd_compl_null (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i)) (n : ℕ) :
    P (Gd Z hmeas n)ᶜ = 0 := by
  rw [Gd, compl_compl, measure_toMeasurable]
  have h : ∀ᵐ ω ∂P, (∀ i, IsCadlag (fun t => Z n ω t i)) ∧
      ∀ k j, Z n ω (dy k j) = gq Z hmeas n k j ω :=
    (hcad n).and (ae_all_iff.2 fun k => ae_all_iff.2 fun j => (hmeas n (dy k j)).ae_eq_mk)
  rw [ae_iff] at h
  exact h

theorem mem_Gd {hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P} {n : ℕ} {ω : Ω}
    (hω : ω ∈ Gd Z hmeas n) :
    (∀ i, IsCadlag (fun t => Z n ω t i)) ∧ ∀ k j, Z n ω (dy k j) = gq Z hmeas n k j ω := by
  by_contra h
  exact hω (subset_toMeasurable P _ h)

theorem Zv_meas (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ) (t : ℝ≥0) :
    Measurable (Zv Z hmeas n t) := by
  have hT : Continuous (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    PiLp.continuous_toLp 2 _
  refine measurable_of_tendsto_metrizable (f := fun k ω => (Gd Z hmeas n).indicator
    (fun ω => (WithLp.toLp 2 (gq Z hmeas n k ⌈(t : ℝ) * 2 ^ k⌉₊ ω) : EuclideanSpace ℝ (Fin m))) ω)
    (fun k => ((WithLp.measurable_toLp 2 (Fin m → ℝ)).comp
      (AEMeasurable.measurable_mk _)).indicator (Gd_meas hmeas n)) ?_
  refine tendsto_pi_nhds.2 fun ω => ?_
  by_cases hω : ω ∈ Gd Z hmeas n
  · simp only [Zv, Set.indicator_of_mem hω]
    have hg := mem_Gd hω
    have : (fun k => (WithLp.toLp 2 (gq Z hmeas n k ⌈(t : ℝ) * 2 ^ k⌉₊ ω) :
        EuclideanSpace ℝ (Fin m))) =
        fun k => (WithLp.toLp 2 (Z n ω (qk k t)) : EuclideanSpace ℝ (Fin m)) := by
      funext k; rw [← hg.2]; rfl
    rw [this]
    exact (hT.tendsto _).comp (tendsto_pi_nhds.2 fun i =>
      ((hg.1 i).1 t t.2).tendsto.comp (qk_tendsto t))
  · simp only [Zv, Set.indicator_of_notMem hω]
    exact tendsto_const_nhds

theorem Zv_cadlag (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P) (n : ℕ) :
    EthierKurtz.HasCadlagPaths (Zv Z hmeas n) := by
  intro ω
  by_cases hω : ω ∈ Gd Z hmeas n
  · simp only [Zv, Set.indicator_of_mem hω]
    exact path_cadlag (mem_Gd hω).1
  · simp only [Zv, Set.indicator_of_notMem hω]
    exact ⟨fun t => continuousWithinAt_const, fun t _ => ⟨0, tendsto_const_nhds⟩⟩

theorem Zv_ae (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i)) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t, Zv Z hmeas n t ω = WithLp.toLp 2 (Z n ω t) := by
  have : ∀ᵐ ω ∂P, ω ∈ Gd Z hmeas n := by
    rw [ae_iff]; exact Gd_compl_null hmeas hcad n
  filter_upwards [this] with ω hω t
  simp only [Zv, Set.indicator_of_mem hω]


abbrev CPath (m : ℕ) := {x : ℝ≥0 → EuclideanSpace ℝ (Fin m) // Continuous x}
abbrev DPath (m : ℕ) := {x : ℝ≥0 → EuclideanSpace ℝ (Fin m) //
  (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧ ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)}

theorem ctight_main (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ → Fin m → ℝ)
    (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i))
    (hct : IsCTight P Z) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (Zlim : Ω' → ℝ → Fin m → ℝ), IsProbabilityMeasure P' ∧
      (∀ ω (i : Fin m), ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0)) ∧
      CouplingConverges P P' (fun k => Z (ψ k)) Zlim := by
  -- compact containment
  have hB : ∀ T : ℝ≥0, ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ n in atTop,
      P {w | ∃ t : ℝ≥0, t ≤ T ∧ R < ‖Zv Z hmeas n t w‖} ≤ ENNReal.ofReal η := by
    intro T η hη
    obtain ⟨K, hK⟩ := hct.1 T T.2 η hη
    refine ⟨max K 0, ?_⟩
    filter_upwards [hK] with n hn
    have hsub : {w | ∃ t : ℝ≥0, t ≤ T ∧ max K 0 < ‖Zv Z hmeas n t w‖} ⊆
        (Gd Z hmeas n)ᶜ ∪ {ω | ENNReal.ofReal K < supDist (Z n ω) (fun _ _ => 0) T} := by
      rintro w ⟨t, htT, hR⟩
      by_cases hw : w ∈ Gd Z hmeas n
      · right
        simp only [Zv, Set.indicator_of_mem hw] at hR
        have hx : max K 0 < ∑ i, |Z n w t i| := lt_of_lt_of_le hR (eucl_le_l1 _)
        have h2 : ENNReal.ofReal (∑ i, |Z n w t i|) ≤ supDist (Z n w) (fun _ _ => 0) T := by
          unfold supDist
          exact le_iSup₂_of_le (t : ℝ) ⟨t.2, htT⟩ (by simp)
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
          (by linarith [le_max_right K 0])).2 (lt_of_le_of_lt (le_max_left _ _) hx)) h2
      · left; exact hw
    calc _ ≤ P ((Gd Z hmeas n)ᶜ ∪ {ω | ENNReal.ofReal K < supDist (Z n ω) (fun _ _ => 0) T}) :=
          measure_mono hsub
      _ ≤ P (Gd Z hmeas n)ᶜ + P {ω | ENNReal.ofReal K < supDist (Z n ω) (fun _ _ => 0) T} :=
          measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal η := by rw [Gd_compl_null hmeas hcad n]; exact add_le_add le_rfl hn
      _ = _ := zero_add _
  -- modulus
  have hmod : ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖Zv Z hmeas n s w - Zv Z hmeas n t w‖} ≤ ENNReal.ofReal η := by
    intro T ε η hε hη
    obtain ⟨δ, hδ, hev⟩ := hct.2 T T.2 (ε / 2) (by linarith) η hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hev] with n hn
    have hsub : {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
        ε ≤ ‖Zv Z hmeas n s w - Zv Z hmeas n t w‖} ⊆
        (Gd Z hmeas n)ᶜ ∪ {ω | ENNReal.ofReal (ε / 2) < modulus (Z n ω) T δ} := by
      rintro w ⟨s, t, hsT, htT, hst, hX⟩
      by_cases hw : w ∈ Gd Z hmeas n
      · right
        simp only [Zv, Set.indicator_of_mem hw, ← WithLp.toLp_sub] at hX
        have hx : ε ≤ ∑ i, |Z n w s i - Z n w t i| := by
          have := eucl_le_l1 (Z n w s - Z n w t)
          simp only [Pi.sub_apply] at this
          linarith
        have h2 : ENNReal.ofReal (∑ i, |Z n w s i - Z n w t i|) ≤ modulus (Z n w) T δ := by
          unfold modulus
          refine le_iSup_of_le (s : ℝ) (le_iSup_of_le (t : ℝ) (le_iSup_of_le
            ⟨⟨s.2, hsT⟩, ⟨t.2, htT⟩, ?_⟩ le_rfl))
          rw [NNReal.dist_eq] at hst; exact hst
        refine lt_of_lt_of_le ?_ ((ENNReal.ofReal_le_ofReal hx).trans h2)
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
      · left; exact hw
    calc _ ≤ P ((Gd Z hmeas n)ᶜ ∪ {ω | ENNReal.ofReal (ε / 2) < modulus (Z n ω) T δ}) :=
          measure_mono hsub
      _ ≤ P (Gd Z hmeas n)ᶜ + P {ω | ENNReal.ofReal (ε / 2) < modulus (Z n ω) T δ} :=
          measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal η := by rw [Gd_compl_null hmeas hcad n]; exact add_le_add le_rfl hn
      _ = _ := zero_add _
  obtain ⟨ψ, hψ, Q, hQ, hlaw, hconv⟩ := EthierKurtz.cadlag_subsequence_coupling
    (Ω := fun _ => Ω) (fun _ => P) (fun n => Zv Z hmeas n) (fun n t => Zv_meas hmeas n t)
    (fun n => Zv_cadlag hmeas n) hB hmod
  have hcoord : ∀ i : Fin m, Continuous fun v : EuclideanSpace ℝ (Fin m) => WithLp.ofLp v i :=
    fun i => (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  let Ylim : CPath m × (ℕ → DPath m) → ℝ → Fin m → ℝ := fun z t => WithLp.ofLp (z.1.val t.toNNReal)
  let Y : ℕ → CPath m × (ℕ → DPath m) → ℝ → Fin m → ℝ := fun k z t => WithLp.ofLp ((z.2 k).val t.toNNReal)
  have hΦ : Measurable fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) => WithLp.ofLp (x t) :=
    measurable_pi_lambda _ fun t => (WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply t)
  have hYlim_meas : Measurable fun z (t : ℝ≥0) => Ylim z t := by
    have : (fun z (t : ℝ≥0) => Ylim z t) = (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) =>
        WithLp.ofLp (x t)) ∘ (fun z => z.1.val) := by
      funext z t; simp [Ylim]
    rw [this]
    exact hΦ.comp (measurable_subtype_coe.comp measurable_fst)
  refine ⟨ψ, hψ, _, inferInstance, Q, Ylim, hQ, fun z i => ?_, _, inferInstance, Q, Y, Ylim, hQ,
    Eventually.of_forall fun k => ?_, IdentDistrib.refl hYlim_meas.aemeasurable,
    fun k z i => ?_, ?_⟩
  · exact ((hcoord i).comp (z.1.2.comp continuous_real_toNNReal)).continuousOn
  · have hg : Measurable fun z : CPath m × (ℕ → DPath m) => ((z.2 k).val : ℝ≥0 → EuclideanSpace ℝ (Fin m)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)
    have hh : Measurable fun w (t : ℝ≥0) => Zv Z hmeas (ψ k) t w :=
      measurable_pi_lambda _ fun t => Zv_meas hmeas (ψ k) t
    have hid : IdentDistrib (fun z : CPath m × (ℕ → DPath m) => ((z.2 k).val : ℝ≥0 → EuclideanSpace ℝ (Fin m)))
        (fun w (t : ℝ≥0) => Zv Z hmeas (ψ k) t w) Q P :=
      ⟨hg.aemeasurable, hh.aemeasurable, hlaw k⟩
    have h1 := hid.comp hΦ
    have hae : ((fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) => WithLp.ofLp (x t)) ∘
        fun w (t : ℝ≥0) => Zv Z hmeas (ψ k) t w) =ᵐ[P] fun ω (t : ℝ≥0) => Z (ψ k) ω t := by
      filter_upwards [Zv_ae hmeas hcad (ψ k)] with ω hω
      funext t
      simp only [Function.comp_apply, hω t]
    have h2 := h1.trans (IdentDistrib.of_ae_eq (hΦ.comp hh).aemeasurable hae)
    have : (fun z (t : ℝ≥0) => Y k z t) = (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) =>
        WithLp.ofLp (x t)) ∘ (fun z : CPath m × (ℕ → DPath m) => ((z.2 k).val : ℝ≥0 → EuclideanSpace ℝ (Fin m))) := by
      funext z t; simp [Y]
    rw [this]
    exact h2
  · have hx := (z.2 k).2
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · exact (hcoord i).continuousAt.comp_continuousWithinAt ((hx.1 t.toNNReal).comp
        continuous_real_toNNReal.continuousWithinAt
        (fun r hr => Set.mem_Ici.2 (Real.toNNReal_le_toNNReal (Set.mem_Ici.1 hr))))
    · obtain ⟨v, hv⟩ := hx.2 t.toNNReal (Real.toNNReal_pos.2 ht)
      have htn : Tendsto Real.toNNReal (𝓝[<] t) (𝓝[<] t.toNNReal) :=
        continuous_real_toNNReal.continuousWithinAt.tendsto_nhdsWithin
          (fun r hr => (Real.toNNReal_lt_toNNReal_iff ht).2 hr)
      exact ⟨WithLp.ofLp v i, ((hcoord i).tendsto v).comp (hv.comp htn)⟩
  · filter_upwards [hconv] with z hz t ht
    refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
    rcases eq_or_ne e ⊤ with rfl | hne
    · exact Eventually.of_forall fun _ => le_top
    have he' : 0 < e.toReal := ENNReal.toReal_pos he.ne' hne
    set ε := e.toReal / (m + 1) with hεdef
    have hε : 0 < ε := by positivity
    filter_upwards [hz t.toNNReal ε hε] with n hn
    unfold supDist
    refine iSup₂_le fun s hs => ?_
    have h := hn s.toNNReal (Real.toNNReal_le_toNNReal hs.2)
    have hsum : ∑ i, |Y n z s i - Ylim z s i| ≤ ∑ _i : Fin m, ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := coord_le_eucl ((z.2 n).val s.toNNReal - z.1.val s.toNNReal) i
      simp only [WithLp.ofLp_sub, Pi.sub_apply] at this
      exact this.trans h.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hme : (m : ℝ) * ε ≤ e.toReal := by
      rw [hεdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    calc ENNReal.ofReal (∑ i, |Y n z s i - Ylim z s i|) ≤ ENNReal.ofReal e.toReal :=
          ENNReal.ofReal_le_ofReal (hsum.trans hme)
      _ = e := ENNReal.ofReal_toReal hne

end Aux_RankBasedSDI_ct

open RankBasedSDI.LoadBalancing BellWilliams2001.ThresholdPolicy in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (Z : ℕ → Ω → ℝ → Fin m → ℝ)
    (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i))
    (hct : IsCTight P Z) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (Zlim : Ω' → ℝ → Fin m → ℝ), IsProbabilityMeasure P' ∧
      (∀ ω (i : Fin m), ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0)) ∧
      CouplingConverges P P' (fun k => Z (ψ k)) Zlim :=
  Aux_RankBasedSDI_ct.ctight_main P Z hmeas hcad hct
