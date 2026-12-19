-- Prove2me | solution 1 for ReputationExit.commitment_set_nonempty_of_single_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:35:58.928724+00:00
-- url     : https://prove2.me/submissions/e38fcb26-a9a2-4a64-8d32-3d124eb5d5d0

import Theorems.hex_5f.hex_c5.Thm_ReputationExit_footnote_22_limit_value_increasing
import Theorems.hex_3b.hex_d0.Thm_ReputationExit_nash_survival_upper
import Theorems.hex_c6.hex_62.Thm_ReputationExit_nash_survival_risk_dominant
import Theorems.hex_70.hex_3a.Thm_ReputationExit_regime_nash_nonempty
import Theorems.hex_e0.hex_91.Thm_ReputationExit_signal_dominance_small_noise
import Theorems.hex_30.hex_7d.Thm_ReputationExit_commitment_set_nonempty_of_band_crossing

set_option autoImplicit false
set_option maxHeartbeats 1000000



namespace ReputationExit.FN22CAux

open ReputationExit MeasureTheory Set Filter Topology

theorem gainMixed_pure' (G : RegimeGame) (ς : ℝ) {C : Set ℝ} (c : C) (π : ℝ → ℝ) (x : ℝ) :
    G.gainMixed ς (PMF.pure c) π x = G.gain ς c π x := by
  unfold RegimeGame.gainMixed
  rw [tsum_eq_single c]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

/-- The Nash set at a pure cost depends only on the cost, not on the ambient action set. -/
theorem nash_transfer (G : RegimeGame) (ς : ℝ) {C C' : Set ℝ} (c : C) (c' : C')
    (h : (c : ℝ) = c') : G.nash ς (PMF.pure c) = G.nash ς (PMF.pure c') := by
  ext π
  simp only [RegimeGame.nash, Set.mem_ofPred_eq, gainMixed_pure', h]

theorem tail_lt_one (p : ℝ → ℝ) (hpc : Continuous p) (hppos : ∀ x, 0 < p x)
    (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (t : ℝ) : ∫ θ in Ici t, p θ < 1 := by
  have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := p) (a := t - 1) (b := t)
    hpi.integrableOn hpi.integrableOn
  have hpos : 0 < ∫ x in (t - 1)..t, p x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hpc.intervalIntegrable _ _)
      (fun x _ => hppos x) (by linarith)
  have hle : ∫ θ in Ici (t - 1), p θ ≤ ∫ θ, p θ :=
    setIntegral_le_integral hpi (Eventually.of_forall fun x => (hppos x).le)
  linarith

theorem tail_eq (p : ℝ → ℝ) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (t : ℝ) :
    1 - ∫ θ in Iic t, p θ = ∫ θ in Ici t, p θ := by
  have h := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (f := p) (b := t)
    hpi.integrableOn hpi.integrableOn
  rw [integral_Ici_eq_integral_Ioi]
  linarith

theorem tail_cont (p : ℝ → ℝ) (hpc : Continuous p) (hpi : Integrable p) :
    Continuous (fun t => ∫ θ in Ici t, p θ) := by
  have e : (fun t => ∫ θ in Ici t, p θ) =
      fun t => (∫ θ in Ici (0 : ℝ), p θ) - ∫ x in (0 : ℝ)..t, p x := by
    funext t
    have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := p) (a := (0 : ℝ))
      (b := t) hpi.integrableOn hpi.integrableOn
    linarith
  rw [e]
  refine continuous_const.sub ?_
  exact continuous_iff_continuousAt.2 fun t => (hpc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

theorem gmono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : a / (1 - a) ≤ b / (1 - b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem main (G : RegimeGame) (hκ : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    (∀ c ∈ G.cstarZero, c ≠ 0) ∧ ∃ r > 0, ∀ c ∈ G.cstarZero, r ≤ c := by
  obtain ⟨_, hκm, hκ0, _⟩ := hκ
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ := fun t => ∫ θ in Ici t, G.p θ with hF
  have hFlt : ∀ t, F t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ F t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous F := tail_cont G.p hpc hpi
  obtain ⟨-, ε, hε, hW⟩ := ReputationExit.footnote_22_limit_value_increasing G.p G.kappa hpc hpi
    (hppos 1) (hFlt 1) hκ0 hκ'
  set W0 : ℝ := F 1 / (1 - F 1) with hW0
  have hW0nn : 0 ≤ W0 := div_nonneg (hF0 1) (by linarith [hFlt 1])
  set c0 : ℝ := min (ε / 2) (G.cmax / 2) with hc0
  have hc0pos : 0 < c0 := lt_min (by linarith) (by linarith [G.cmax_pos])
  have hc0ε : c0 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc0cmax : c0 ≤ G.cmax := le_trans (min_le_right _ _) (by linarith [G.cmax_pos])
  set θ0 : ℝ := 1 / (1 + c0) with hθ0
  set k0 : ℝ := G.kappa c0 with hk0
  set W1 : ℝ := F θ0 * (1 - k0) / (1 - F θ0) with hW1
  have hW01 : W0 < W1 := by
    have h := hW c0 ⟨hc0pos, hc0ε⟩
    have e1 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
    simp only [e1, hκ0, sub_zero, mul_one] at h
    exact h
  have hk01 : k0 < 1 := by
    by_contra hcon
    push Not at hcon
    have : W1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hF0 θ0) (by linarith)) (by linarith [hFlt θ0])
    linarith
  set d : ℝ := W1 - W0 with hd
  have hdpos : 0 < d := by linarith
  -- lower parameter η1
  set φ : ℝ → ℝ := fun η => F (θ0 + η) * (1 - k0) / (1 - F (θ0 + η)) with hφ
  have hφc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun η : ℝ => F (θ0 + η)) 0 :=
      (hFc.comp (continuous_const.add continuous_id)).continuousAt
    exact (h1.mul continuousAt_const).div (continuousAt_const.sub h1)
      (by simp only [add_zero]; linarith [hFlt θ0])
  have hφ0 : φ 0 = W1 := by simp only [hφ, add_zero, hW1]
  have hevφ : ∀ᶠ η in 𝓝[>] (0 : ℝ), W0 + d / 2 < φ η := by
    have : ∀ᶠ η in 𝓝 (0 : ℝ), W0 + d / 2 < φ η :=
      hφc.eventually (lt_mem_nhds (by rw [hφ0]; linarith))
    exact nhdsWithin_le_nhds this
  obtain ⟨η1, hη1φ, hη1pos⟩ := (hevφ.and self_mem_nhdsWithin).exists
  have hη1pos' : (0 : ℝ) < η1 := hη1pos
  -- upper parameter r
  set ψ : ℝ → ℝ := fun r => F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r)) with hψ
  have hψc : ContinuousAt ψ 0 := by
    have h0 : ContinuousAt (fun r : ℝ => 1 / (1 + r) - r) 0 :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).sub
        continuousAt_id
    have h1 : ContinuousAt (fun r : ℝ => F (1 / (1 + r) - r)) 0 :=
      hFc.continuousAt.comp h0
    exact h1.div (continuousAt_const.sub h1) (by
      have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
      simp only [e]; linarith [hFlt 1])
  have hψ0 : ψ 0 = W0 := by
    have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
    simp only [hψ, e, hW0]
  have hκcont : ContinuousAt G.kappa 0 := hκ'.continuousAt
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax) ∧ 0 < r := by
    have a1 : ∀ᶠ r in 𝓝 (0 : ℝ), ψ r < W0 + d / 2 :=
      hψc.eventually (gt_mem_nhds (by rw [hψ0]; linarith))
    have a2 : ∀ᶠ r in 𝓝 (0 : ℝ), G.kappa r < 1 :=
      hκcont.eventually (gt_mem_nhds (by rw [hκ0]; norm_num))
    have a3 : ∀ᶠ r in 𝓝 (0 : ℝ), r < G.cmax := gt_mem_nhds G.cmax_pos
    have b : ∀ᶠ r in 𝓝[>] (0 : ℝ), ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax :=
      nhdsWithin_le_nhds (a1.and (a2.and a3))
    exact b.and self_mem_nhdsWithin
  obtain ⟨r, ⟨hrψ, hrκ, hrcmax⟩, hrpos⟩ := hevr.exists
  have hrpos' : (0 : ℝ) < r := hrpos
  -- noise thresholds
  obtain ⟨ς2, hς2, HL⟩ := ReputationExit.nash_survival_risk_dominant G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos hη1pos'
  obtain ⟨ς3, hς3, HU0⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos one_pos
  obtain ⟨ς4, hς4, HUr⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hrpos' hrpos'
  set ς0 : ℝ := min (min ς1 ς2) (min ς3 ς4) with hς0
  have hς0pos : 0 < ς0 := lt_min (lt_min hς1 hς2) (lt_min hς3 hς4)
  have hς0_1 : ς0 ≤ ς1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hς0_2 : ς0 ≤ ς2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hς0_3 : ς0 ≤ ς3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hς0_4 : ς0 ≤ ς4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsurv0 : ∀ (ς : ℝ) (π : AttackProfile), 0 ≤ G.survivalProb ς π.1 := fun ς π =>
    integral_nonneg (fun θ => (hppos θ).le)
  -- key claim: small-noise commitment actions stay above r
  have claim : ∀ ς ∈ Ioo 0 ς0, ∀ c ∈ G.commitmentSet ς, r < c := by
    intro ς hς c hc
    have hςpos : 0 < ς := hς.1
    have hA : G.Assumption3 ς := hA3 ς ⟨hς.1, lt_of_lt_of_le hς.2 hς0_1⟩
    obtain ⟨cc, hcc, rfl⟩ := hc
    by_contra hcon
    push Not at hcon
    have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
    let c0' : (G.fullEnv ς).C := ⟨c0, ⟨hc0pos.le, hc0cmax⟩⟩
    have hstack := hcc c0'
    -- lower bound at c0
    have hlow : φ η1 ≤ (G.fullEnv ς).lowerResp 1 c0' := by
      obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
        (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure c0')
      refine le_csInf ⟨_, π, hπ, rfl⟩ ?_
      rintro _ ⟨π', hπ', rfl⟩
      have hL := HL ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_2⟩ hA c0' rfl π' hπ'
      rw [tail_eq G.p hpi hp1] at hL
      have hπ'1 : π' ∈ G.nash ς (PMF.pure (⟨c0, rfl⟩ : ({c0} : Set ℝ))) := by
        rw [← nash_transfer G ς c0' (⟨c0, rfl⟩ : ({c0} : Set ℝ)) rfl]; exact hπ'
      have hU := HU0 ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_3⟩ hA
        (singleton_subset_iff.2 ⟨hc0pos.le, le_rfl⟩) _ π' hπ'1
      have hS1 : G.survivalProb ς π'.1 < 1 := lt_of_le_of_lt hU (hFlt _)
      show F (θ0 + η1) * (1 - k0) / (1 - F (θ0 + η1)) ≤
        G.survivalProb ς π'.1 * (1 - G.kappa c0) / (1 - 1 * G.survivalProb ς π'.1)
      rw [one_mul, div_le_div_iff₀ (by linarith) (by linarith)]
      have : 0 ≤ 1 - k0 := by linarith
      nlinarith [mul_nonneg this (sub_nonneg.2 hL)]
    -- upper bound at cc
    have hupp : (G.fullEnv ς).lowerResp 1 cc ≤ ψ r := by
      have hcc0 : 0 ≤ (cc : ℝ) := hmem.1
      have hκcc0 : 0 ≤ G.kappa cc := by
        rw [← hκ0]
        exact hκm.monotoneOn ⟨le_rfl, G.cmax_pos.le⟩ hmem hcc0
      have hκcc1 : G.kappa cc < 1 :=
        lt_of_le_of_lt (hκm.monotoneOn hmem ⟨hrpos'.le, hrcmax.le⟩ hcon) hrκ
      have bound : ∀ π ∈ G.nash ς (PMF.pure cc),
          0 ≤ (G.fullEnv ς).repeatedValue 1 π cc ∧ (G.fullEnv ς).repeatedValue 1 π cc ≤ ψ r := by
        intro π hπ
        have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
          rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
        have hU := HUr ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_4⟩ hA
          (singleton_subset_iff.2 ⟨hcc0, hcon⟩) _ π hπ1
        have hS0 := hsurv0 ς π
        have hFr := hFlt (1 / (1 + r) - r)
        have hS1 : G.survivalProb ς π.1 < 1 := lt_of_le_of_lt hU hFr
        show 0 ≤ G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ∧
          G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ≤
            F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r))
        rw [one_mul]
        refine ⟨div_nonneg (mul_nonneg hS0 (by linarith)) (by linarith), ?_⟩
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg hS0 (sub_nonneg.2 hU), mul_nonneg hS0 hκcc0,
          mul_nonneg (mul_nonneg hS0 hκcc0) (sub_nonneg.2 hFr.le)]
      obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
        (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure cc)
      have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π cc) '' (G.fullEnv ς).resp (PMF.pure cc)) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨π', hπ', rfl⟩
        exact (bound π' hπ').1
      exact le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) (bound π hπ).2
    linarith
  have hev : ∀ (ςn cn : ℕ → ℝ), Tendsto ςn atTop (𝓝[>] 0) →
      (∀ k, cn k ∈ G.commitmentSet (ςn k)) → ∀ᶠ k in atTop, r < cn k := by
    intro ςn cn hςn hcn
    have h1 : ∀ᶠ k in atTop, ςn k ∈ Ioo 0 ς0 := hςn.eventually (Ioo_mem_nhdsGT hς0pos)
    exact h1.mono fun k hk => claim _ hk _ (hcn k)
  have hge : ∀ c ∈ G.cstarZero, r ≤ c := by
    rintro c ⟨ςn, cn, hςn, hcn, hlim⟩
    exact ge_of_tendsto hlim ((hev ςn cn hςn hcn).mono fun k hk => hk.le)
  refine ⟨fun c hc h0 => ?_, r, hrpos', hge⟩
  have := hge c hc
  rw [h0] at this
  linarith

end ReputationExit.FN22CAux



namespace ReputationExit.CSN0Aux

open ReputationExit ReputationExit.FN22CAux MeasureTheory Set Filter Topology

theorem low_cost_dominated (G : RegimeGame) (hκ : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    ∃ r > 0, ∃ c0 : ℝ, r < c0 ∧ c0 ≤ G.cmax ∧ ∃ ς0 > 0, ∀ ς ∈ Ioo 0 ς0,
      ∀ cc c0' : (G.fullEnv ς).C, (cc : ℝ) ≤ r → (c0' : ℝ) = c0 →
        (G.fullEnv ς).lowerResp 1 cc < (G.fullEnv ς).lowerResp 1 c0' := by
  obtain ⟨_, hκm, hκ0, _⟩ := hκ
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ := fun t => ∫ θ in Ici t, G.p θ with hF
  have hFlt : ∀ t, F t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ F t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous F := tail_cont G.p hpc hpi
  obtain ⟨-, ε, hε, hW⟩ := ReputationExit.footnote_22_limit_value_increasing G.p G.kappa hpc hpi
    (hppos 1) (hFlt 1) hκ0 hκ'
  set W0 : ℝ := F 1 / (1 - F 1) with hW0
  have hW0nn : 0 ≤ W0 := div_nonneg (hF0 1) (by linarith [hFlt 1])
  set c0 : ℝ := min (ε / 2) (G.cmax / 2) with hc0
  have hc0pos : 0 < c0 := lt_min (by linarith) (by linarith [G.cmax_pos])
  have hc0ε : c0 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc0cmax : c0 ≤ G.cmax := le_trans (min_le_right _ _) (by linarith [G.cmax_pos])
  set θ0 : ℝ := 1 / (1 + c0) with hθ0
  set k0 : ℝ := G.kappa c0 with hk0
  set W1 : ℝ := F θ0 * (1 - k0) / (1 - F θ0) with hW1
  have hW01 : W0 < W1 := by
    have h := hW c0 ⟨hc0pos, hc0ε⟩
    have e1 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
    simp only [e1, hκ0, sub_zero, mul_one] at h
    exact h
  have hk01 : k0 < 1 := by
    by_contra hcon
    push Not at hcon
    have : W1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hF0 θ0) (by linarith)) (by linarith [hFlt θ0])
    linarith
  set d : ℝ := W1 - W0 with hd
  have hdpos : 0 < d := by linarith
  -- lower parameter η1
  set φ : ℝ → ℝ := fun η => F (θ0 + η) * (1 - k0) / (1 - F (θ0 + η)) with hφ
  have hφc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun η : ℝ => F (θ0 + η)) 0 :=
      (hFc.comp (continuous_const.add continuous_id)).continuousAt
    exact (h1.mul continuousAt_const).div (continuousAt_const.sub h1)
      (by simp only [add_zero]; linarith [hFlt θ0])
  have hφ0 : φ 0 = W1 := by simp only [hφ, add_zero, hW1]
  have hevφ : ∀ᶠ η in 𝓝[>] (0 : ℝ), W0 + d / 2 < φ η := by
    have : ∀ᶠ η in 𝓝 (0 : ℝ), W0 + d / 2 < φ η :=
      hφc.eventually (lt_mem_nhds (by rw [hφ0]; linarith))
    exact nhdsWithin_le_nhds this
  obtain ⟨η1, hη1φ, hη1pos⟩ := (hevφ.and self_mem_nhdsWithin).exists
  have hη1pos' : (0 : ℝ) < η1 := hη1pos
  -- upper parameter r
  set ψ : ℝ → ℝ := fun r => F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r)) with hψ
  have hψc : ContinuousAt ψ 0 := by
    have h0 : ContinuousAt (fun r : ℝ => 1 / (1 + r) - r) 0 :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).sub
        continuousAt_id
    have h1 : ContinuousAt (fun r : ℝ => F (1 / (1 + r) - r)) 0 :=
      hFc.continuousAt.comp h0
    exact h1.div (continuousAt_const.sub h1) (by
      have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
      simp only [e]; linarith [hFlt 1])
  have hψ0 : ψ 0 = W0 := by
    have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
    simp only [hψ, e, hW0]
  have hκcont : ContinuousAt G.kappa 0 := hκ'.continuousAt
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax ∧ r < c0) ∧ 0 < r := by
    have a1 : ∀ᶠ r in 𝓝 (0 : ℝ), ψ r < W0 + d / 2 :=
      hψc.eventually (gt_mem_nhds (by rw [hψ0]; linarith))
    have a2 : ∀ᶠ r in 𝓝 (0 : ℝ), G.kappa r < 1 :=
      hκcont.eventually (gt_mem_nhds (by rw [hκ0]; norm_num))
    have a3 : ∀ᶠ r in 𝓝 (0 : ℝ), r < G.cmax := gt_mem_nhds G.cmax_pos
    have a4 : ∀ᶠ r in 𝓝 (0 : ℝ), r < c0 := gt_mem_nhds hc0pos
    have b : ∀ᶠ r in 𝓝[>] (0 : ℝ), ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax ∧ r < c0 :=
      nhdsWithin_le_nhds (a1.and (a2.and (a3.and a4)))
    exact b.and self_mem_nhdsWithin
  obtain ⟨r, ⟨hrψ, hrκ, hrcmax, hrc0⟩, hrpos⟩ := hevr.exists
  have hrpos' : (0 : ℝ) < r := hrpos
  -- noise thresholds
  obtain ⟨ς2, hς2, HL⟩ := ReputationExit.nash_survival_risk_dominant G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos hη1pos'
  obtain ⟨ς3, hς3, HU0⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos one_pos
  obtain ⟨ς4, hς4, HUr⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hrpos' hrpos'
  set ς0 : ℝ := min (min ς1 ς2) (min ς3 ς4) with hς0
  have hς0pos : 0 < ς0 := lt_min (lt_min hς1 hς2) (lt_min hς3 hς4)
  have hς0_1 : ς0 ≤ ς1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hς0_2 : ς0 ≤ ς2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hς0_3 : ς0 ≤ ς3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hς0_4 : ς0 ≤ ς4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsurv0 : ∀ (ς : ℝ) (π : AttackProfile), 0 ≤ G.survivalProb ς π.1 := fun ς π =>
    integral_nonneg (fun θ => (hppos θ).le)
  -- key claim: small-noise commitment actions stay above r
  refine ⟨r, hrpos', c0, hrc0, hc0cmax, ς0, hς0pos, ?_⟩
  intro ς hς cc c0'' hcon hc0''
  have hςpos : 0 < ς := hς.1
  have hA : G.Assumption3 ς := hA3 ς ⟨hς.1, lt_of_lt_of_le hς.2 hς0_1⟩
  have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
  have hc0eq : c0'' = (⟨c0, ⟨hc0pos.le, hc0cmax⟩⟩ : (G.fullEnv ς).C) := Subtype.ext hc0''
  subst hc0eq
  set c0' : (G.fullEnv ς).C := ⟨c0, ⟨hc0pos.le, hc0cmax⟩⟩ with hc0'def
  -- lower bound at c0
  have hlow : φ η1 ≤ (G.fullEnv ς).lowerResp 1 c0' := by
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure c0')
    refine le_csInf ⟨_, π, hπ, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    have hL := HL ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_2⟩ hA c0' rfl π' hπ'
    rw [tail_eq G.p hpi hp1] at hL
    have hπ'1 : π' ∈ G.nash ς (PMF.pure (⟨c0, rfl⟩ : ({c0} : Set ℝ))) := by
      rw [← nash_transfer G ς c0' (⟨c0, rfl⟩ : ({c0} : Set ℝ)) rfl]; exact hπ'
    have hU := HU0 ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_3⟩ hA
      (singleton_subset_iff.2 ⟨hc0pos.le, le_rfl⟩) _ π' hπ'1
    have hS1 : G.survivalProb ς π'.1 < 1 := lt_of_le_of_lt hU (hFlt _)
    show F (θ0 + η1) * (1 - k0) / (1 - F (θ0 + η1)) ≤
      G.survivalProb ς π'.1 * (1 - G.kappa c0) / (1 - 1 * G.survivalProb ς π'.1)
    rw [one_mul, div_le_div_iff₀ (by linarith) (by linarith)]
    have : 0 ≤ 1 - k0 := by linarith
    nlinarith [mul_nonneg this (sub_nonneg.2 hL)]
  -- upper bound at cc
  have hupp : (G.fullEnv ς).lowerResp 1 cc ≤ ψ r := by
    have hcc0 : 0 ≤ (cc : ℝ) := hmem.1
    have hκcc0 : 0 ≤ G.kappa cc := by
      rw [← hκ0]
      exact hκm.monotoneOn ⟨le_rfl, G.cmax_pos.le⟩ hmem hcc0
    have hκcc1 : G.kappa cc < 1 :=
      lt_of_le_of_lt (hκm.monotoneOn hmem ⟨hrpos'.le, hrcmax.le⟩ hcon) hrκ
    have bound : ∀ π ∈ G.nash ς (PMF.pure cc),
        0 ≤ (G.fullEnv ς).repeatedValue 1 π cc ∧ (G.fullEnv ς).repeatedValue 1 π cc ≤ ψ r := by
      intro π hπ
      have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
        rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
      have hU := HUr ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_4⟩ hA
        (singleton_subset_iff.2 ⟨hcc0, hcon⟩) _ π hπ1
      have hS0 := hsurv0 ς π
      have hFr := hFlt (1 / (1 + r) - r)
      have hS1 : G.survivalProb ς π.1 < 1 := lt_of_le_of_lt hU hFr
      show 0 ≤ G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ∧
        G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ≤
          F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r))
      rw [one_mul]
      refine ⟨div_nonneg (mul_nonneg hS0 (by linarith)) (by linarith), ?_⟩
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg hS0 (sub_nonneg.2 hU), mul_nonneg hS0 hκcc0,
        mul_nonneg (mul_nonneg hS0 hκcc0) (sub_nonneg.2 hFr.le)]
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure cc)
    have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π cc) '' (G.fullEnv ς).resp (PMF.pure cc)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      exact (bound π' hπ').1
    exact le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) (bound π hπ).2
  linarith

end ReputationExit.CSN0Aux


/-! # Nonempty commitment sets from single crossing on a band of costs -/

namespace ReputationExit.QA

open ReputationExit MeasureTheory Set Filter Topology

/-- **Commitment sets are nonempty wherever single crossing holds on `[r, cmax]`.** -/
theorem nonempty_of_crossing (G : RegimeGame) (hκG : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo (0 : ℝ) ς1, G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) :
    ∃ r > 0, r ≤ G.cmax ∧ ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0,
      (∀ c ∈ Icc r G.cmax, ∃ xs : ℝ,
        (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
        (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0)) →
      (G.commitmentSet ς).Nonempty := by
  obtain ⟨r, hr, c0, hrc0, hc0m, ςa, hςa, Hlow⟩ :=
    ReputationExit.CSN0Aux.low_cost_dominated G hκG hκ' ς1 hς1 hA3
  have hrm : r ≤ G.cmax := hrc0.le.trans hc0m
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, -⟩ := hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  obtain ⟨ςb, hςb, Hdom⟩ := ReputationExit.signal_dominance_small_noise G hqc hpc hqpos hppos
    hqb hpb hqi hq1 hpi hr hrm
  refine ⟨r, hr, hrm, min (min ςa ςb) ς1, lt_min (lt_min hςa hςb) hς1, ?_⟩
  intro ς hς hcross
  have hςpos : 0 < ς := hς.1
  have hςa' : ς < ςa := lt_of_lt_of_le hς.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hςb' : ς < ςb := lt_of_lt_of_le hς.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hς1' : ς < ς1 := lt_of_lt_of_le hς.2 (min_le_right _ _)
  have hA := hA3 ς ⟨hςpos, hς1'⟩
  refine ReputationExit.commitment_set_nonempty_of_band_crossing G hκG hςpos hA hvar hr hrm le_rfl
    (fun c hc => Hdom ς ⟨hςpos, hςb'⟩ hA c hc) hcross ?_
  intro d hd
  have hdmem : (d : ℝ) ∈ Icc 0 G.cmax := d.2
  have hdr : (d : ℝ) ≤ r := by
    by_contra h; push Not at h; exact hd ⟨h.le, hdmem.2⟩
  let e : (G.fullEnv ς).C := ⟨c0, ⟨(hr.trans hrc0).le, hc0m⟩⟩
  exact ⟨e, ⟨hrc0.le, hc0m⟩, (Hlow ς ⟨hςpos, hςa'⟩ d e hdr rfl).le⟩

end ReputationExit.QA


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame) (hκG : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo (0 : ℝ) ς1, G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) :
    ∃ r > 0, r ≤ G.cmax ∧ ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0,
      (∀ c ∈ Set.Icc r G.cmax, ∃ xs : ℝ,
        (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
        (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0)) →
      (G.commitmentSet ς).Nonempty := by
  exact ReputationExit.QA.nonempty_of_crossing G hκG hκ' ς1 hς1 hA3 hvar
