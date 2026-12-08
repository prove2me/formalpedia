-- Prove2me | solution 1 for ObsArrivalPricing.buyer_problem_solvable
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T23:04:10.715614+00:00
-- url     : https://prove2.me/submissions/b8e3dad0-8cf6-4059-b04f-fdffaee036fa

import Mathlib
import Definitions.hex_4f.hex_59.Def_ObsArrivalPricing_Model

open MeasureTheory Set Filter Topology
open scoped ENNReal

open ObsArrivalPricing

private lemma isPurchase_unique {μ : ℝ} {p : ℝ → ℝ} {τ v t₁ t₂ : ℝ}
    (h₁ : IsPurchase μ p τ v t₁) (h₂ : IsPurchase μ p τ v t₂) : t₁ = t₂ := by
  have hU : U μ p v t₁ = U μ p v t₂ :=
    le_antisymm (h₂.2.2.1 t₁ h₁.1) (h₁.2.2.1 t₂ h₂.1)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [h₂.2.2.2 t₁ h₁.1 hlt]
  · linarith [h₁.2.2.2 t₂ h₂.1 hgt]

private lemma purchaseTime_eq_some_iff {μ : ℝ} {p : ℝ → ℝ} {τ v t : ℝ} :
    purchaseTime μ p τ v = some t ↔ IsPurchase μ p τ v t := by
  unfold purchaseTime
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · intro ht
      exact isPurchase_unique (Classical.choose_spec h) ht
  · simp only [false_iff]
    exact fun ht => h ⟨t, ht⟩

private lemma upperSemicontinuousOn_U {μ vbar : ℝ} {p : ℝ → ℝ}
    (hp : IsAdmissible vbar p) (v : ℝ) :
    UpperSemicontinuousOn (U μ p v) (Ici 0) := by
  intro x hx y hy
  have hce : 0 < Real.exp (-μ * x) := Real.exp_pos (-μ * x)
  have hlt : v - p x < y / Real.exp (-μ * x) := by
    rw [lt_div_iff₀ hce]
    simpa [U, mul_comm] using hy
  let m : ℝ := (v - p x + y / Real.exp (-μ * x)) / 2
  have hm1 : v - m < p x := by dsimp only [m]; linarith
  have hm2 : Real.exp (-μ * x) * m < y := by
    have : m < y / Real.exp (-μ * x) := by dsimp only [m]; linarith
    have := (lt_div_iff₀ hce).mp this
    linarith
  have h1 : ∀ᶠ z in 𝓝[Ici 0] x, v - m < p z := hp.1 x hx (v - m) hm1
  have hcont : Continuous (fun z : ℝ => Real.exp (-μ * z) * m) := by fun_prop
  have h2 : ∀ᶠ z in 𝓝[Ici 0] x, Real.exp (-μ * z) * m < y :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually (Iio_mem_nhds hm2))
  filter_upwards [h1, h2] with z hz1 hz2
  have hz_lt : v - p z < m := by linarith
  have hmul : Real.exp (-μ * z) * (v - p z) < Real.exp (-μ * z) * m :=
    mul_lt_mul_of_pos_left hz_lt (Real.exp_pos _)
  exact lt_trans hmul hz2

private lemma bddAbove_U_image {μ vbar : ℝ} (hμ : 0 < μ) {p : ℝ → ℝ}
    (hp : IsAdmissible vbar p) {τ : ℝ} (hτ : 0 ≤ τ) (v : ℝ) :
    BddAbove (U μ p v '' Ici τ) := by
  refine ⟨max v 0, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs0 : 0 ≤ s := le_trans hτ hs
  have hps : 0 ≤ p s := (hp.2.1 s hs0).1
  have hexp_le : Real.exp (-μ * s) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have h1 : v - p s ≤ max v 0 := le_trans (by linarith) (le_max_left v 0)
  have h2 : Real.exp (-μ * s) * (v - p s) ≤ Real.exp (-μ * s) * max v 0 :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have h3 : Real.exp (-μ * s) * max v 0 ≤ 1 * max v 0 :=
    mul_le_mul_of_nonneg_right hexp_le (le_max_right v 0)
  simpa [U] using le_trans h2 h3

private lemma exists_max_on_Icc_of_usc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : UpperSemicontinuousOn f (Icc a b)) (hbdd : BddAbove (f '' Icc a b)) :
    ∃ x ∈ Icc a b, ∀ y ∈ Icc a b, f y ≤ f x := by
  have hne : (f '' Icc a b).Nonempty := ⟨f a, a, left_mem_Icc.mpr hab, rfl⟩
  set L : ℝ := sSup (f '' Icc a b)
  have hle : ∀ y ∈ Icc a b, f y ≤ L := fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
  have hex : ∀ n : ℕ, ∃ x ∈ Icc a b, L - 1 / ((n : ℝ) + 1) < f x := by
    intro n
    have hlt : L - 1 / ((n : ℝ) + 1) < L := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨x, hx, hfx⟩
  choose seq hseq_mem hseq_gt using hex
  obtain ⟨x, hx_mem, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hseq_mem
  refine ⟨x, hx_mem, fun y hy => le_trans (hle y hy) ?_⟩
  by_contra hlt
  push Not at hlt
  let m : ℝ := (f x + L) / 2
  have hm1 : f x < m := by dsimp only [m]; linarith
  have hm2 : m < L := by dsimp only [m]; linarith
  have husc : ∀ᶠ z in 𝓝[Icc a b] x, f z < m := hf x hx_mem m hm1
  have htend_within : Tendsto (seq ∘ φ) atTop (𝓝[Icc a b] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_tend, Filter.Eventually.of_forall fun k => hseq_mem (φ k)⟩
  have hev1 : ∀ᶠ k in atTop, f (seq (φ k)) < m := htend_within.eventually husc
  have htend_inv : Tendsto (fun k : ℕ => L - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (L - 0)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_const_nhds.sub (h1.comp hφ_mono.tendsto_atTop)
  rw [sub_zero] at htend_inv
  have hev2 : ∀ᶠ k in atTop, m < L - 1 / ((φ k : ℝ) + 1) :=
    htend_inv.eventually (Ioi_mem_nhds hm2)
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  linarith [hseq_gt (φ k)]

theorem solution {μ vbar : ℝ} (hμ : 0 < μ) {p : ℝ → ℝ}
    (hp : IsAdmissible vbar p) {τ : ℝ} (hτ : 0 ≤ τ) (v : ℝ) :
    ((∃ t, IsPurchase μ p τ v t) ↔ ∃ s, τ ≤ s ∧ 0 ≤ U μ p v s) ∧
      ∀ t, purchaseTime μ p τ v = some t ↔ IsPurchase μ p τ v t := by
  refine ⟨?_, fun t => purchaseTime_eq_some_iff⟩
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, ht.1, ht.2.1⟩
  · rintro ⟨s₀, hs₀τ, hs₀U⟩
    have hbdd : BddAbove (U μ p v '' Ici τ) := bddAbove_U_image hμ hp hτ v
    have himg_ne : (U μ p v '' Ici τ).Nonempty := ⟨U μ p v s₀, s₀, hs₀τ, rfl⟩
    set M : ℝ := sSup (U μ p v '' Ici τ)
    have hU_le_M : ∀ s, τ ≤ s → U μ p v s ≤ M := fun s hs =>
      le_csSup hbdd ⟨s, hs, rfl⟩
    have hM_nonneg : 0 ≤ M := le_trans hs₀U (hU_le_M s₀ hs₀τ)
    have hA_ne : ({s ∈ Ici τ | U μ p v s = M}).Nonempty := by
      rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
      · refine ⟨s₀, hs₀τ, le_antisymm (hU_le_M s₀ hs₀τ) ?_⟩
        linarith
      · have hv_pos : 0 < v := by
          have hex : ∃ y ∈ U μ p v '' Ici τ, 0 < y := exists_lt_of_lt_csSup himg_ne hMpos
          rcases hex with ⟨_, ⟨s, hs, rfl⟩, hpos⟩
          have hps : 0 ≤ p s := (hp.2.1 s (le_trans hτ hs)).1
          have hvsub : 0 < v - p s := by
            have := hpos
            unfold U at this
            exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp this
          linarith
        set K : ℝ := max τ (Real.log (2 * v / M) / μ + 1)
        have hτK : τ ≤ K := le_max_left _ _
        have htail : ∀ s, K ≤ s → U μ p v s < M / 2 := by
          intro s hsK
          have hs0 : 0 ≤ s := le_trans hτ (le_trans hτK hsK)
          have hps : 0 ≤ p s := (hp.2.1 s hs0).1
          have hs_gt : Real.log (2 * v / M) / μ < s := by
            have : Real.log (2 * v / M) / μ + 1 ≤ K := le_max_right _ _
            linarith
          have hμs : Real.log (2 * v / M) < μ * s := by
            have := (div_lt_iff₀ hμ).mp hs_gt
            linarith
          have hexp_gt : 2 * v / M < Real.exp (μ * s) := by
            have hpos : 0 < 2 * v / M := by positivity
            calc 2 * v / M = Real.exp (Real.log (2 * v / M)) := (Real.exp_log hpos).symm
              _ < Real.exp (μ * s) := Real.exp_lt_exp.mpr hμs
          have hexp_mul : Real.exp (-μ * s) * v < M / 2 := by
            have h1 : 2 * v < Real.exp (μ * s) * M := (div_lt_iff₀ hMpos).mp hexp_gt
            have h2 : v < (M / 2) * Real.exp (μ * s) := by linarith
            have h3 : Real.exp (-μ * s) * Real.exp (μ * s) = 1 := by
              rw [← Real.exp_add]
              simp
            have h4 := mul_lt_mul_of_pos_left h2 (Real.exp_pos (-μ * s))
            calc Real.exp (-μ * s) * v < Real.exp (-μ * s) * ((M / 2) * Real.exp (μ * s)) := h4
              _ = (M / 2) * (Real.exp (-μ * s) * Real.exp (μ * s)) := by ring
              _ = M / 2 := by rw [h3, mul_one]
          have hle : U μ p v s ≤ Real.exp (-μ * s) * v := by
            unfold U
            exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          exact lt_of_le_of_lt hle hexp_mul
        have husc_Icc : UpperSemicontinuousOn (U μ p v) (Icc τ K) :=
          (upperSemicontinuousOn_U hp v).mono (fun s hs => mem_Ici.mpr (le_trans hτ hs.1))
        have hbdd_Icc : BddAbove (U μ p v '' Icc τ K) :=
          hbdd.mono (image_mono fun s hs => mem_Ici.mpr hs.1)
        obtain ⟨s₁, hs₁, hs₁_max⟩ := exists_max_on_Icc_of_usc hτK husc_Icc hbdd_Icc
        refine ⟨s₁, hs₁.1, le_antisymm (hU_le_M s₁ hs₁.1) ?_⟩
        have hM2_le : M / 2 ≤ U μ p v s₁ := by
          obtain ⟨_, ⟨s', hs', rfl⟩, hs'gt⟩ := exists_lt_of_lt_csSup himg_ne (by linarith : M / 2 < M)
          have hs'K : s' ≤ K := by
            by_contra hlt
            push Not at hlt
            linarith [htail s' hlt.le]
          exact le_trans hs'gt.le (hs₁_max s' ⟨hs', hs'K⟩)
        refine csSup_le himg_ne ?_
        rintro _ ⟨s, hs, rfl⟩
        by_cases hsK : s ≤ K
        · exact hs₁_max s ⟨hs, hsK⟩
        · push Not at hsK
          exact le_trans (htail s hsK.le).le hM2_le
    set A : Set ℝ := {s ∈ Ici τ | U μ p v s = M}
    have hA_bdd : BddBelow A := ⟨τ, fun s hs => hs.1⟩
    set tstar : ℝ := sInf A
    have hτ_le : τ ≤ tstar := le_csInf hA_ne (fun s hs => hs.1)
    have htstar_U : U μ p v tstar = M := by
      refine le_antisymm (hU_le_M tstar hτ_le) ?_
      by_contra hlt
      push Not at hlt
      have husc := upperSemicontinuousOn_U hp v tstar (mem_Ici.mpr (le_trans hτ hτ_le)) M hlt
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at husc
      obtain ⟨δ, hδ, hball⟩ := husc
      obtain ⟨a, haA, ha_lt⟩ := exists_lt_of_csInf_lt hA_ne (by linarith : tstar < tstar + δ)
      have ht_le_a : tstar ≤ a := csInf_le hA_bdd haA
      have hdist : dist a tstar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      have hltM : U μ p v a < M := hball hdist (mem_Ici.mpr (le_trans hτ haA.1))
      linarith [haA.2]
    refine ⟨tstar, hτ_le, by linarith, ?_, ?_⟩
    · intro s hs
      rw [htstar_U]
      exact hU_le_M s hs
    · intro s hs hlt
      rw [htstar_U]
      have hle : U μ p v s ≤ M := hU_le_M s hs
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hsA : s ∈ A := ⟨hs, heq⟩
      linarith [csInf_le hA_bdd hsA]
