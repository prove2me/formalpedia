-- Prove2me | solution 1 for IncentInfoAcq.closed_cutoff_choices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:20:53.815398+00:00
-- url     : https://prove2.me/submissions/9a5632ee-126a-41cc-a05c-f15f6d99f565

import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
open IncentInfoAcq Set Filter Topology MeasureTheory
private lemma cdf_deriv (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (c : ℝ → ℝ)
    (hc : LowerSemicontinuousOn c (Ici 0))
    (hlim : ∃ L : ℝ, 1 < L ∧ ∀ᶠ μ in atTop, L ≤ c μ)
    (K : Set (ℝ × ℝ)) (hK : IsClosed K) :
    IsClosed {d : ℝ | 0 ≤ d ∧ ∃ μ : ℝ, (d, μ) ∈ K ∧
      IsBestPrecision (fun ν => E ϕ ν (cutoff d)) c μ ∧ 0 ≤ E ϕ μ (cutoff d) - c μ} := by
  obtain ⟨L,hL,hcost⟩ := hlim
  obtain ⟨B,hB⟩ := eventually_atTop.1 hcost
  let F (d μ : ℝ) := 2 * cdf ϕ (μ * d) - 1
  have hF {d μ : ℝ} (hd : 0 ≤ d) (hμ : 0 ≤ μ) : E ϕ μ (cutoff d) = F d μ :=
    (cutoff_truthful ϕ hϕ d μ hd hμ).2
  have hcont : Continuous (cdf ϕ) := continuous_iff_continuousAt.mpr fun x =>
    (cdf_deriv ϕ hϕ x).continuousAt
  have hle (d μ : ℝ) : F d μ ≤ 1 := by
    have h' := setIntegral_le_integral hϕ.2.2.1 (ae_of_all _ hϕ.2.1) (s := Iic (μ*d))
    rw [hϕ.2.2.2.1] at h'
    change 2 * (∫ x in Iic (μ*d), ϕ x) - 1 ≤ 1
    linarith
  let J := Icc (0:ℝ) B
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (ℝ × J) := {p | 0 ≤ p.1 ∧ (p.1, (p.2:ℝ)) ∈ K ∧
    c p.2 ≤ F p.1 p.2 ∧ ∀ ν : ℝ, 0 ≤ ν → c p.2 ≤ F p.1 p.2 - F p.1 ν + c ν}
  have epi := (lowerSemicontinuousOn_iff_isClosed_epigraph isClosed_Ici).mp hc
  have close (g : ℝ × J → ℝ) (hg : Continuous g) :
      IsClosed {p : ℝ × J | c p.2 ≤ g p} := by
    have hp := epi.preimage ((continuous_subtype_val.comp continuous_snd).prodMk hg)
    simpa [preimage, show ∀ p : ℝ × J, 0 ≤ (p.2:ℝ) from fun p => p.2.2.1] using hp
  have hclosed : IsClosed S := by
    apply (isClosed_le continuous_const continuous_fst).inter
    apply (hK.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).inter
    apply (close _ (by dsimp [F]; fun_prop)).inter
    change IsClosed {p : ℝ × J | ∀ ν : ℝ, 0 ≤ ν → c p.2 ≤ F p.1 p.2 - F p.1 ν + c ν}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ν => isClosed_iInter fun _ => close _ (by dsimp [F]; fun_prop)
  convert isClosedMap_fst_of_compactSpace S hclosed using 1
  ext d
  constructor
  · rintro ⟨hd, μ,hk,hbest,hir⟩
    have hm := hbest.1
    rw [hF hd hm] at hir
    have hb : μ ≤ B := by
      by_contra! hh
      linarith [hB μ hh.le,hle d μ]
    refine ⟨(d,⟨μ,hm,hb⟩),⟨hd,hk,by linarith,?_⟩,rfl⟩
    intro ν hν
    have h := hbest.2 ν hν
    dsimp only at h ⊢
    rw [hF hd hm,hF hd hν] at h
    linarith
  · rintro ⟨⟨d',μ⟩,⟨hd,hk,hir,hbest⟩,rfl⟩
    refine ⟨hd,μ,hk,⟨μ.2.1,?_⟩,?_⟩
    · intro ν hν
      dsimp only
      rw [hF hd hν,hF hd μ.2.1]
      linarith [hbest ν hν]
    · rw [hF hd μ.2.1]
      linarith
