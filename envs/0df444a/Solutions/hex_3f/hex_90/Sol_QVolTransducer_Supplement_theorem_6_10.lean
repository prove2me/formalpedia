-- Prove2me | solution 1 for QVolTransducer.Supplement.theorem_6_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:47:52.740499+00:00
-- url     : https://prove2.me/submissions/42fed606-5bf8-41b1-9927-6be7495587c0

import Mathlib
import Definitions.hex_7a.hex_6b.Def_QVolTransducer_Supplement_measCond

set_option autoImplicit false

open QVolTransducer.Supplement
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace T610Aux

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Stationarity makes the flow symmetric. -/
lemma flow_symm (P : Kernel Ω Ω) [IsMarkovKernel P] (π : Measure Ω) [IsFiniteMeasure π]
    (hstat : IsStationaryWrt (fun x => P x) π) (A : Set Ω) (hA : MeasurableSet A) :
    ∫⁻ x in A, P x Aᶜ ∂π = ∫⁻ x in Aᶜ, P x A ∂π := by
  have h1 : π A = ∫⁻ x in A, P x A ∂π + ∫⁻ x in Aᶜ, P x A ∂π := by
    rw [lintegral_add_compl _ hA]
    exact (hstat A hA).symm
  have h2 : π A = ∫⁻ x in A, P x A ∂π + ∫⁻ x in A, P x Aᶜ ∂π := by
    rw [← lintegral_add_left (Kernel.measurable_coe P hA)]
    have : ∀ x, P x A + P x Aᶜ = 1 := fun x => by
      rw [measure_add_measure_compl hA, measure_univ]
    simp only [this, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      one_mul]
  have hfin : ∫⁻ x in A, P x A ∂π ≠ ⊤ := by
    apply ne_top_of_le_ne_top (measure_ne_top π A)
    calc ∫⁻ x in A, P x A ∂π ≤ ∫⁻ x in A, 1 ∂π := lintegral_mono (fun x => prob_le_one)
      _ = π A := by simp
  rw [h1] at h2
  exact ((ENNReal.add_right_inj hfin).mp h2).symm

/-- `P x B ≤ P' x B + η` from the total variation hypothesis. -/
lemma le_add_of_tv (P P' : Kernel Ω Ω) [IsMarkovKernel P] [IsMarkovKernel P'] (η : ℝ)
    (htv : ∀ x (A : Set Ω), MeasurableSet A → |(P x A).toReal - (P' x A).toReal| ≤ η)
    (x : Ω) (B : Set Ω) (hB : MeasurableSet B) : P x B ≤ P' x B + ENNReal.ofReal η := by
  have h := (abs_le.mp (htv x B hB)).2
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (htv x B hB)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P x) B),
    ← ENNReal.ofReal_toReal (measure_ne_top (P' x) B), ← ENNReal.ofReal_add ENNReal.toReal_nonneg hη]
  apply ENNReal.ofReal_le_ofReal
  linarith

lemma core (P P' : Kernel Ω Ω) [IsMarkovKernel P] [IsMarkovKernel P'] (π π' : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (hstat' : IsStationaryWrt (fun x => P' x) π')
    (hac : π' ≪ π) (η ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ : ξ < 1 / 4)
    (htv : ∀ x (A : Set Ω), MeasurableSet A → |(P x A).toReal - (P' x A).toReal| ≤ η)
    (hrn : ∀ᵐ x ∂π', |(π'.rnDeriv π x).toReal - 1| ≤ ξ)
    (A : Set Ω) (hA : MeasurableSet A) (hA0 : 0 < π' A) (hAc : π' A ≤ π' Aᶜ) :
    ENNReal.ofReal ((1 - ξ) / (1 + ξ)) * measCond (fun x => P x) π * π' A ≤
      ∫⁻ x in A, P' x Aᶜ ∂π' + 2 * ENNReal.ofReal η * π' A := by
  set f := π'.rnDeriv π with hf
  set G : Set Ω := {x | |(f x).toReal - 1| ≤ ξ} with hGdef
  have hfmeas : Measurable f := Measure.measurable_rnDeriv π' π
  have hGm : MeasurableSet G :=
    measurableSet_le ((hfmeas.ennreal_toReal.sub_const 1).abs) measurable_const
  have hGc : π' Gᶜ = 0 := ae_iff.mp hrn
  have hfG : ∀ x ∈ G, ENNReal.ofReal (1 - ξ) ≤ f x ∧ f x ≤ ENNReal.ofReal (1 + ξ) := by
    intro x hx
    have h := abs_le.mp (show |(f x).toReal - 1| ≤ ξ from hx)
    have hne : f x ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.toReal_top] at h
      linarith [h.1]
    constructor
    · rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal (by linarith [h.1])
    · rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal (by linarith [h.2])
  -- transfer inequalities
  have tr_lo : ∀ E : Set Ω, MeasurableSet E → ∀ g : Ω → ℝ≥0∞, Measurable g →
      ENNReal.ofReal (1 - ξ) * ∫⁻ x in E ∩ G, g x ∂π ≤ ∫⁻ x in E ∩ G, g x ∂π' := by
    intro E hE g hg
    rw [← setLIntegral_rnDeriv_mul hac hg.aemeasurable (hE.inter hGm),
      ← lintegral_const_mul _ hg]
    apply setLIntegral_mono' (hE.inter hGm)
    intro x hx
    exact mul_le_mul_left (hfG x hx.2).1 _
  have tr_hi : ∀ E : Set Ω, MeasurableSet E → ∀ g : Ω → ℝ≥0∞, Measurable g →
      ∫⁻ x in E ∩ G, g x ∂π' ≤ ENNReal.ofReal (1 + ξ) * ∫⁻ x in E ∩ G, g x ∂π := by
    intro E hE g hg
    rw [← setLIntegral_rnDeriv_mul hac hg.aemeasurable (hE.inter hGm),
      ← lintegral_const_mul _ hg]
    apply setLIntegral_mono' (hE.inter hGm)
    intro x hx
    exact mul_le_mul_left (hfG x hx.2).2 _
  have hone : ∀ (ν : Measure Ω) (E : Set Ω), ∫⁻ x in E, (fun _ => (1 : ℝ≥0∞)) x ∂ν = ν E := by
    intro ν E
    simp
  have hπ'G : ∀ E : Set Ω, MeasurableSet E → π' (E ∩ G) = π' E := by
    intro E hE
    have h1 := measure_inter_add_sdiff E hGm (μ := π')
    have h2 : π' (E \ G) = 0 := measure_mono_null (fun x hx => hx.2) hGc
    rw [h2, add_zero] at h1
    exact h1
  have mlo : ∀ E : Set Ω, MeasurableSet E → ENNReal.ofReal (1 - ξ) * π (E ∩ G) ≤ π' E := by
    intro E hE
    have := tr_lo E hE (fun _ => 1) measurable_const
    rw [hone, hone, hπ'G E hE] at this
    exact this
  have mhi : ∀ E : Set Ω, MeasurableSet E → π' E ≤ ENNReal.ofReal (1 + ξ) * π (E ∩ G) := by
    intro E hE
    have := tr_hi E hE (fun _ => 1) measurable_const
    rw [hone, hone, hπ'G E hE] at this
    exact this
  set A₁ := A ∩ G with hA₁
  have hA₁m : MeasurableSet A₁ := hA.inter hGm
  have s1 : ENNReal.ofReal (1 - ξ) * π A₁ ≤ π' A := mlo A hA
  have s2 : π' A ≤ ENNReal.ofReal (1 + ξ) * π A₁ := mhi A hA
  have s3 : π' Aᶜ ≤ ENNReal.ofReal (1 + ξ) * π (Aᶜ ∩ G) := mhi Aᶜ hA.compl
  have hsub : Aᶜ ∩ G ⊆ A₁ᶜ := by
    intro x hx hx'
    exact hx.1 hx'.1
  have hA₁pos : 0 < π A₁ := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at s2
    exact (ne_of_gt hA0) (le_antisymm s2 (zero_le))
  have hA₁cpos : 0 < π A₁ᶜ := by
    rw [pos_iff_ne_zero]
    intro h0
    have h1 : π (Aᶜ ∩ G) = 0 := measure_mono_null hsub h0
    rw [h1, mul_zero] at s3
    have : π' Aᶜ = 0 := le_antisymm s3 (zero_le)
    rw [this] at hAc
    exact (ne_of_gt hA0) (le_antisymm hAc (zero_le))
  have hA₁lt : π A₁ < 1 := by
    by_contra h
    push Not at h
    have h1 : π A₁ = 1 := le_antisymm prob_le_one h
    have h2 := prob_compl_eq_one_sub hA₁m (μ := π)
    rw [h1, tsub_self] at h2
    rw [h2] at hA₁cpos
    exact lt_irrefl 0 hA₁cpos
  set M := min (π A₁) (π A₁ᶜ) with hM
  have s5 : measCond (fun x => P x) π * M ≤ ∫⁻ x in A₁, P x A₁ᶜ ∂π := by
    have hle : measCond (fun x => P x) π ≤ (∫⁻ x in A₁, P x A₁ᶜ ∂π) / M :=
      iInf₂_le (f := fun (B : Set Ω) (_ : MeasurableSet B ∧ 0 < π B ∧ π B < 1) =>
        (∫⁻ x in B, P x Bᶜ ∂π) / min (π B) (π Bᶜ)) A₁ ⟨hA₁m, hA₁pos, hA₁lt⟩
    have hmin0 : M ≠ 0 := (lt_min hA₁pos hA₁cpos).ne'
    have hmintop : M ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top π A₁) (min_le_left _ _)
    exact (ENNReal.le_div_iff_mul_le (Or.inl hmin0) (Or.inl hmintop)).mp hle
  have s6 : π' A ≤ ENNReal.ofReal (1 + ξ) * M := by
    rcases min_cases (π A₁) (π A₁ᶜ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hM, h]; exact s2
    · rw [hM, h]
      calc π' A ≤ π' Aᶜ := hAc
        _ ≤ ENNReal.ofReal (1 + ξ) * π (Aᶜ ∩ G) := s3
        _ ≤ ENNReal.ofReal (1 + ξ) * π A₁ᶜ := mul_le_mul_right (measure_mono hsub) _
  have s3' : ∫⁻ x in A₁, P x A₁ᶜ ∂π ≤ ∫⁻ x in A₁, P x Aᶜ ∂π + ∫⁻ x in A₁, P x Gᶜ ∂π := by
    rw [← lintegral_add_left (Kernel.measurable_coe P hA.compl)]
    apply lintegral_mono
    intro x
    calc P x A₁ᶜ = P x (Aᶜ ∪ Gᶜ) := by rw [hA₁, Set.compl_inter]
      _ ≤ P x Aᶜ + P x Gᶜ := measure_union_le _ _
  have s4 : ∫⁻ x in A₁, P x Gᶜ ∂π ≤ ENNReal.ofReal η * π A₁ := by
    set N : Set Ω := {x | 0 < P' x Gᶜ} with hNdef
    have hNm : MeasurableSet N := measurableSet_lt measurable_const (Kernel.measurable_coe P' hGm.compl)
    have hN' : π' N = 0 := by
      have hst := hstat' Gᶜ hGm.compl
      rw [hGc] at hst
      have hae := (lintegral_eq_zero_iff (Kernel.measurable_coe P' hGm.compl)).mp hst
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with x hx
      simp only [hNdef, Set.mem_setOf_eq, Pi.zero_apply] at hx ⊢
      rw [hx]
      exact lt_irrefl 0
    have hN : π (N ∩ G) = 0 := by
      have h1 := mlo N hNm
      rw [hN'] at h1
      have h2 : ENNReal.ofReal (1 - ξ) * π (N ∩ G) = 0 := le_antisymm h1 (zero_le)
      rcases mul_eq_zero.mp h2 with h | h
      · exfalso
        rw [ENNReal.ofReal_eq_zero] at h
        linarith
      · exact h
    calc ∫⁻ x in A₁, P x Gᶜ ∂π ≤ ∫⁻ x in A₁, ENNReal.ofReal η ∂π := by
          apply lintegral_mono_ae
          rw [ae_restrict_iff' hA₁m]
          have := (measure_eq_zero_iff_ae_notMem).mp hN
          filter_upwards [this] with x hx hxA
          have hxN : ¬ (0 < P' x Gᶜ) := fun h => hx ⟨h, hxA.2⟩
          have hP'0 : P' x Gᶜ = 0 := by
            push Not at hxN
            exact le_antisymm hxN (zero_le)
          have := le_add_of_tv P P' η htv x Gᶜ hGm.compl
          rw [hP'0, zero_add] at this
          exact this
      _ = ENNReal.ofReal η * π A₁ := by rw [setLIntegral_const]
  have s2' : ENNReal.ofReal (1 - ξ) * ∫⁻ x in A₁, P x Aᶜ ∂π ≤ ∫⁻ x in A, P x Aᶜ ∂π' := by
    calc ENNReal.ofReal (1 - ξ) * ∫⁻ x in A₁, P x Aᶜ ∂π
        ≤ ∫⁻ x in A ∩ G, P x Aᶜ ∂π' := tr_lo A hA _ (Kernel.measurable_coe P hA.compl)
      _ ≤ ∫⁻ x in A, P x Aᶜ ∂π' := lintegral_mono_set Set.inter_subset_left
  have s1' : ∫⁻ x in A, P x Aᶜ ∂π' ≤ ∫⁻ x in A, P' x Aᶜ ∂π' + ENNReal.ofReal η * π' A := by
    calc ∫⁻ x in A, P x Aᶜ ∂π' ≤ ∫⁻ x in A, (P' x Aᶜ + ENNReal.ofReal η) ∂π' :=
          lintegral_mono (fun x => le_add_of_tv P P' η htv x Aᶜ hA.compl)
      _ = ∫⁻ x in A, P' x Aᶜ ∂π' + ENNReal.ofReal η * π' A := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have hqb : ENNReal.ofReal ((1 - ξ) / (1 + ξ)) * ENNReal.ofReal (1 + ξ) =
      ENNReal.ofReal (1 - ξ) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
    congr 1
    field_simp
  calc ENNReal.ofReal ((1 - ξ) / (1 + ξ)) * measCond (fun x => P x) π * π' A
      ≤ ENNReal.ofReal ((1 - ξ) / (1 + ξ)) * measCond (fun x => P x) π *
          (ENNReal.ofReal (1 + ξ) * M) := mul_le_mul_right s6 _
    _ = ENNReal.ofReal (1 - ξ) * (measCond (fun x => P x) π * M) := by
        rw [← hqb]
        ring
    _ ≤ ENNReal.ofReal (1 - ξ) * ∫⁻ x in A₁, P x A₁ᶜ ∂π := mul_le_mul_right s5 _
    _ ≤ ENNReal.ofReal (1 - ξ) * (∫⁻ x in A₁, P x Aᶜ ∂π + ∫⁻ x in A₁, P x Gᶜ ∂π) :=
        mul_le_mul_right s3' _
    _ = ENNReal.ofReal (1 - ξ) * ∫⁻ x in A₁, P x Aᶜ ∂π +
          ENNReal.ofReal (1 - ξ) * ∫⁻ x in A₁, P x Gᶜ ∂π := mul_add _ _ _
    _ ≤ ∫⁻ x in A, P x Aᶜ ∂π' + ENNReal.ofReal (1 - ξ) * (ENNReal.ofReal η * π A₁) :=
        add_le_add s2' (mul_le_mul_right s4 _)
    _ ≤ (∫⁻ x in A, P' x Aᶜ ∂π' + ENNReal.ofReal η * π' A) + ENNReal.ofReal η * π' A := by
        apply add_le_add s1'
        calc ENNReal.ofReal (1 - ξ) * (ENNReal.ofReal η * π A₁)
            = ENNReal.ofReal η * (ENNReal.ofReal (1 - ξ) * π A₁) := by ring
          _ ≤ ENNReal.ofReal η * π' A := mul_le_mul_right s1 _
    _ = ∫⁻ x in A, P' x Aᶜ ∂π' + 2 * ENNReal.ofReal η * π' A := by ring

end T610Aux

theorem solution {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (P P' : Kernel Ω Ω) [IsMarkovKernel P] [IsMarkovKernel P'] (π π' : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (hstat : IsStationaryWrt (fun x => P x) π) (hstat' : IsStationaryWrt (fun x => P' x) π')
    (hac : π' ≪ π) (η ξ : ℝ)
    (htv : ∀ x (A : Set Ω), MeasurableSet A → |(P x A).toReal - (P' x A).toReal| ≤ η)
    (hrn : ∀ᵐ x ∂π', |(π'.rnDeriv π x).toReal - 1| ≤ ξ) (hξ : ξ < 1 / 4) :
    ENNReal.ofReal ((1 - ξ) / (2 * (1 + ξ))) * measCond (fun x => P x) π ≤
        measCond (fun x => P' x) π' + ENNReal.ofReal η ∧
      ENNReal.ofReal (3 / 10) * measCond (fun x => P x) π ≤
        ENNReal.ofReal ((1 - ξ) / (2 * (1 + ξ))) * measCond (fun x => P x) π ∧
      (0 < measCond (fun x => P x) π → measCond (fun x => P x) π < ⊤ →
        3 * (measCond (fun x => P x) π).toReal / 10 - η <
          (measCond (fun x => P x) π).toReal * ((1 - ξ) / (2 * (1 + ξ))) - η) := by

  have hξ0 : 0 ≤ ξ := by
    obtain ⟨x, hx⟩ := hrn.exists
    exact le_trans (abs_nonneg _) hx
  have hη0 : 0 ≤ η := by
    have hne : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := π)
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
      exact zero_ne_one this
    obtain ⟨x⟩ := hne
    exact le_trans (abs_nonneg _) (htv x ∅ MeasurableSet.empty)
  set c := (1 - ξ) / (2 * (1 + ξ)) with hc
  have h310 : (3 : ℝ) / 10 < c := by
    rw [hc, lt_div_iff₀ (by linarith)]
    linarith
  have h2c : ENNReal.ofReal ((1 - ξ) / (1 + ξ)) = 2 * ENNReal.ofReal c := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [hc]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · by_cases hB : ENNReal.ofReal c * measCond (fun x => P x) π ≤ ENNReal.ofReal η
    · exact le_trans hB le_add_self
    · push Not at hB
      have main : ∀ B : Set Ω, MeasurableSet B → 0 < π' B → π' B ≤ π' Bᶜ →
          ENNReal.ofReal c * measCond (fun x => P x) π ≤
            (∫⁻ x in B, P' x Bᶜ ∂π') / π' B + ENNReal.ofReal η := by
        intro B hB hB0 hBc
        have hcore := T610Aux.core P P' π π' hstat' hac η ξ hξ0 hξ htv hrn B hB hB0 hBc
        rw [h2c] at hcore
        set X := ENNReal.ofReal c * measCond (fun x => P x) π with hX
        set E := ENNReal.ofReal η with hE
        set F := ∫⁻ x in B, P' x Bᶜ ∂π' with hF
        have hB0' : π' B ≠ 0 := hB0.ne'
        have hBtop : π' B ≠ ⊤ := measure_ne_top π' B
        have h1 : 2 * X * π' B ≤ F + 2 * E * π' B := by
          calc 2 * X * π' B = 2 * ENNReal.ofReal c * measCond (fun x => P x) π * π' B := by
                rw [hX]; ring
            _ ≤ F + 2 * E * π' B := hcore
        have h2 : 2 * X ≤ F / π' B + 2 * E := by
          have : 2 * X ≤ (F + 2 * E * π' B) / π' B :=
            (ENNReal.le_div_iff_mul_le (Or.inl hB0') (Or.inl hBtop)).mpr h1
          rwa [ENNReal.add_div, ENNReal.mul_div_cancel_right hB0' hBtop] at this
        have hEtop : E ≠ ⊤ := ENNReal.ofReal_ne_top
        have h3 : X + E ≤ (F / π' B + E) + E := by
          calc X + E ≤ X + X := add_le_add le_rfl hB.le
            _ = 2 * X := by ring
            _ ≤ F / π' B + 2 * E := h2
            _ = (F / π' B + E) + E := by ring
        exact (ENNReal.add_le_add_iff_right hEtop).mp h3
      have key : ∀ A : Set Ω, MeasurableSet A ∧ 0 < π' A ∧ π' A < 1 →
          ENNReal.ofReal c * measCond (fun x => P x) π ≤
            (∫⁻ x in A, P' x Aᶜ ∂π') / min (π' A) (π' Aᶜ) + ENNReal.ofReal η := by
        rintro A ⟨hA, hA0, hA1⟩
        by_cases hle : π' A ≤ π' Aᶜ
        · rw [min_eq_left hle]
          exact main A hA hA0 hle
        · push Not at hle
          rw [min_eq_right hle.le, T610Aux.flow_symm P' π' hstat' A hA]
          have hAc0 : 0 < π' Aᶜ := by
            rw [prob_compl_eq_one_sub hA]
            exact tsub_pos_of_lt hA1
          have := main Aᶜ hA.compl hAc0 (by rw [compl_compl]; exact hle.le)
          rwa [compl_compl] at this
      calc ENNReal.ofReal c * measCond (fun x => P x) π
          ≤ ⨅ (A : Set Ω) (_ : MeasurableSet A ∧ 0 < π' A ∧ π' A < 1),
              ((∫⁻ x in A, P' x Aᶜ ∂π') / min (π' A) (π' Aᶜ) + ENNReal.ofReal η) := by
            apply le_iInf₂
            intro A hA
            exact key A hA
        _ = measCond (fun x => P' x) π' + ENNReal.ofReal η := by
            unfold measCond
            simp only [ENNReal.iInf_add]
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h310.le) _
  · intro h0 htop
    have hφ : 0 < (measCond (fun x => P x) π).toReal := ENNReal.toReal_pos h0.ne' htop.ne
    have := mul_lt_mul_of_pos_left h310 hφ
    linarith
