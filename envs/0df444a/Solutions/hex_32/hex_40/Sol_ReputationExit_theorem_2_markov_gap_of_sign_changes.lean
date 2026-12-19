-- Prove2me | solution 1 for ReputationExit.theorem_2_markov_gap_of_sign_changes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:35:55.746019+00:00
-- url     : https://prove2.me/submissions/fba67649-2322-44f2-b373-3136a988f831

import Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold
import Theorems.hex_87.hex_57.Thm_ReputationExit_gain_cost_difference
import Theorems.hex_26.hex_3c.Thm_ReputationExit_cutoff_gain_continuous
import Theorems.hex_23.hex_ea.Thm_ReputationExit_cutoff_survival_threshold

set_option autoImplicit false



/-!
# MG1: three sign changes of the cutoff gain give a gap between Nash values.
-/

namespace ReputationExit.MG

open MeasureTheory Set Filter Topology

noncomputable section

theorem gainMixed_pure (G : RegimeGame) (ς : ℝ) {C : Set ℝ} (c : C) (π : ℝ → ℝ) (x : ℝ) :
    G.gainMixed ς (PMF.pure c) π x = G.gain ς c π x := by
  unfold RegimeGame.gainMixed
  rw [tsum_eq_single c]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

/-- A zero of the cutoff gain is a Nash cutoff. -/
lemma nash_of_zero (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (c : C) (θh : ℝ → ℝ)
    (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    (hc : 0 ≤ (c : ℝ)) {x0 : ℝ} (h0 : G.gain ς c (RegimeGame.cutoff x0).1 x0 = 0) :
    RegimeGame.cutoff x0 ∈ G.nash ς (PMF.pure c) := by
  have hA3' := hA3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfosd, -⟩ := hA3'
  have hg := fun x => (ReputationExit.gain_cost_difference G hς hA3 x0 x θh hθh).1 c
  intro x
  rw [gainMixed_pure G ς c]
  rcases lt_or_ge x x0 with hx | hx
  · have hv : (RegimeGame.cutoff x0).1 x = 1 := by
      simp [RegimeGame.cutoff, Set.indicator, hx]
    refine ⟨fun _ => hv, fun hneg => ?_⟩
    exfalso
    have hmono := hfosd (θh x0) hx.le
    simp only at hmono
    rw [hg x] at hneg
    rw [hg x0] at h0
    have h1c : 0 ≤ 1 + (c : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmono h1c]
  · have hv : (RegimeGame.cutoff x0).1 x = 0 := by
      simp [RegimeGame.cutoff, Set.indicator, not_lt.2 hx]
    refine ⟨fun hpos => ?_, fun _ => hv⟩
    exfalso
    have hmono := hfosd (θh x0) hx
    simp only at hmono
    rw [hg x] at hpos
    rw [hg x0] at h0
    have h1c : 0 ≤ 1 + (c : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmono h1c]

/-- Survival probabilities lie in `[0,1]`. -/
lemma surv_mem (G : RegimeGame) {ς : ℝ} (hA3 : G.Assumption3 ς) (π : ℝ → ℝ) :
    0 ≤ G.survivalProb ς π ∧ G.survivalProb ς π ≤ 1 := by
  obtain ⟨-, -, -, hp, -, -, -, -, hpi, hp1, -⟩ := hA3
  unfold RegimeGame.survivalProb
  refine ⟨integral_nonneg fun θ => (hp θ).le, ?_⟩
  · rw [← hp1]
    exact setIntegral_le_integral hpi (Eventually.of_forall fun θ => (hp θ).le)

lemma val_mono {s t k : ℝ} (hk : 0 < 1 - k) (_hs : 0 ≤ s) (hst : s < t) (ht : t < 1) :
    s * (1 - k) / (1 - 1 * s) < t * (1 - k) / (1 - 1 * t) := by
  rw [one_mul, one_mul, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hk (sub_pos.2 hst)]

lemma val_le {s t k : ℝ} (hk : 0 < 1 - k) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    s * (1 - k) / (1 - 1 * s) ≤ t * (1 - k) / (1 - 1 * t) := by
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  · exact (val_mono hk hs h ht).le

lemma val_nonneg {s k : ℝ} (hk : 0 < 1 - k) (hs : 0 ≤ s) (hs1 : s < 1) :
    0 ≤ s * (1 - k) / (1 - 1 * s) := by
  apply div_nonneg (mul_nonneg hs hk.le); linarith

/-- **Three sign changes of the cutoff gain separate the Nash values.** -/
theorem main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) (cstar : ℝ) (hc0 : 0 < cstar)
    (hκ : G.kappa cstar < 1) (sbar : ℝ) (hsbar : sbar < 1)
    (y1 y2 y3 : ℝ) (h12 : y1 < y2) (h23 : y2 < y3)
    (g1 : 0 < G.gain ς cstar (RegimeGame.cutoff y1).1 y1)
    (g2 : G.gain ς cstar (RegimeGame.cutoff y2).1 y2 < 0)
    (g3 : 0 < G.gain ς cstar (RegimeGame.cutoff y3).1 y3) :
    let E := G.toEnv ς {0, cstar} (by simp)
    let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
    (∀ π ∈ E.resp (PMF.pure cs), E.surv π cs ≤ sbar) →
    E.lowerResp 1 cs < E.upperResp 1 cs ∧
      ∀ p0 : ℝ, E.markovPayoffs cs 1 p0 = (fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs) →
        E.upperStackelberg 1 = E.upperResp 1 cs → E.lowerMarkov cs 1 p0 < E.upperStackelberg 1 := by
  intro E cs hsurv
  have hA3' := hA3
  obtain ⟨-, hpc, hqpos, hppos, -, -, hqi, hq1, hpi, -⟩ := hA3'
  obtain ⟨θh, hθmono, hθh⟩ := ReputationExit.cutoff_threshold G hς hqpos hqi hq1
  have hgain := fun y => (ReputationExit.gain_cost_difference G hς hA3 y y θh hθh).1 cstar
  have hcont := (ReputationExit.cutoff_gain_continuous G hς hA3 θh hθh).2.2.2 cstar
  set g := fun x => G.gain ς cstar (RegimeGame.cutoff x).1 x with hgdef
  obtain ⟨x1, hx1, hgx1⟩ : ∃ x1 ∈ Set.Icc y1 y2, g x1 = 0 :=
    intermediate_value_Icc' h12.le hcont.continuousOn ⟨g2.le, g1.le⟩
  obtain ⟨x2, hx2, hgx2⟩ : ∃ x2 ∈ Set.Icc y2 y3, g x2 = 0 :=
    intermediate_value_Icc h23.le hcont.continuousOn ⟨g2.le, g3.le⟩
  have hx12 : x1 < x2 := by
    rcases eq_or_lt_of_le hx1.2 with h | h
    · rw [h] at hgx1; simp only [hgdef] at hgx1; linarith
    · exact lt_of_lt_of_le h hx2.1
  have hn1 : RegimeGame.cutoff x1 ∈ E.resp (PMF.pure cs) :=
    nash_of_zero G hς hA3 cs θh hθh hc0.le hgx1
  have hn2 : RegimeGame.cutoff x2 ∈ E.resp (PMF.pure cs) :=
    nash_of_zero G hς hA3 cs θh hθh hc0.le hgx2
  -- survival of the two cutoffs
  have hs1 := (ReputationExit.cutoff_survival_threshold G hς hA3 hvar x1 (θh x1) (hθh x1) one_pos).1
  have hs2 := (ReputationExit.cutoff_survival_threshold G hς hA3 hvar x2 (θh x2) (hθh x2) one_pos).1
  have hθ12 : θh x1 < θh x2 := hθmono hx12
  have hint : ∫ θ in Iic (θh x1), G.p θ < ∫ θ in Iic (θh x2), G.p θ := by
    have hsplit : ∫ θ in Iic (θh x2), G.p θ =
        (∫ θ in Iic (θh x1), G.p θ) + ∫ θ in Ioc (θh x1) (θh x2), G.p θ := by
      rw [← Iic_union_Ioc_eq_Iic hθ12.le, setIntegral_union (Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc hpi.integrableOn hpi.integrableOn]
    have hpos : 0 < ∫ θ in Ioc (θh x1) (θh x2), G.p θ := by
      rw [← intervalIntegral.integral_of_le hθ12.le]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        (hpc.intervalIntegrable _ _) (fun θ _ => hppos θ) hθ12
    linarith
  set s1 := G.survivalProb ς (RegimeGame.cutoff x1).1
  set s2 := G.survivalProb ς (RegimeGame.cutoff x2).1
  have hs12 : s2 < s1 := by rw [hs1, hs2]; linarith
  have hk : 0 < 1 - G.kappa cstar := by linarith
  -- values
  have hval : ∀ π : AttackProfile, E.repeatedValue 1 π cs =
      G.survivalProb ς π.1 * (1 - G.kappa cstar) / (1 - 1 * G.survivalProb ς π.1) := fun π => rfl
  have hsle : ∀ π ∈ E.resp (PMF.pure cs), G.survivalProb ς π.1 ≤ sbar := hsurv
  have hbddB : BddBelow ((fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    show 0 ≤ E.repeatedValue 1 π cs
    rw [hval]
    exact val_nonneg hk (surv_mem G hA3 π.1).1 (lt_of_le_of_lt (hsle π hπ) hsbar)
  have hbddA : BddAbove ((fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs)) := by
    refine ⟨sbar * (1 - G.kappa cstar) / (1 - 1 * sbar), ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    show E.repeatedValue 1 π cs ≤ _
    rw [hval]
    exact val_le hk (surv_mem G hA3 π.1).1 (hsle π hπ) hsbar
  have hlt : E.repeatedValue 1 (RegimeGame.cutoff x2) cs < E.repeatedValue 1 (RegimeGame.cutoff x1) cs := by
    rw [hval, hval]
    exact val_mono hk (surv_mem G hA3 _).1 hs12 (lt_of_le_of_lt (hsle _ hn1) hsbar)
  have hlow : E.lowerResp 1 cs ≤ E.repeatedValue 1 (RegimeGame.cutoff x2) cs :=
    csInf_le hbddB ⟨_, hn2, rfl⟩
  have hup : E.repeatedValue 1 (RegimeGame.cutoff x1) cs ≤ E.upperResp 1 cs :=
    le_csSup hbddA ⟨_, hn1, rfl⟩
  have hmain : E.lowerResp 1 cs < E.upperResp 1 cs := by linarith
  refine ⟨hmain, fun p0 hM hU => ?_⟩
  have : E.lowerMarkov cs 1 p0 = E.lowerResp 1 cs := by
    show sInf (E.markovPayoffs cs 1 p0) = _
    rw [hM]; rfl
  rw [this, hU]; exact hmain

end

end ReputationExit.MG


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) (cstar : ℝ) (hc0 : 0 < cstar)
    (hκ : G.kappa cstar < 1) (sbar : ℝ) (hsbar : sbar < 1)
    (y1 y2 y3 : ℝ) (h12 : y1 < y2) (h23 : y2 < y3)
    (g1 : 0 < G.gain ς cstar (RegimeGame.cutoff y1).1 y1)
    (g2 : G.gain ς cstar (RegimeGame.cutoff y2).1 y2 < 0)
    (g3 : 0 < G.gain ς cstar (RegimeGame.cutoff y3).1 y3) :
    let E := G.toEnv ς {0, cstar} (by simp)
    let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
    (∀ π ∈ E.resp (PMF.pure cs), E.surv π cs ≤ sbar) →
    E.lowerResp 1 cs < E.upperResp 1 cs ∧
      ∀ p0 : ℝ, E.markovPayoffs cs 1 p0 = (fun r => E.repeatedValue 1 r cs) '' E.resp (PMF.pure cs) →
        E.upperStackelberg 1 = E.upperResp 1 cs → E.lowerMarkov cs 1 p0 < E.upperStackelberg 1 :=
  ReputationExit.MG.main G hς hA3 hvar cstar hc0 hκ sbar hsbar y1 y2 y3 h12 h23 g1 g2 g3
