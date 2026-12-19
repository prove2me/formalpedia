-- Prove2me | solution 1 for ReputationExit.lower_stackelberg_payoff_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:14:23.301691+00:00
-- url     : https://prove2.me/submissions/bfee5510-9439-4f87-bebb-58750e8ae589

import Theorems.hex_5f.hex_c5.Thm_ReputationExit_footnote_22_limit_value_increasing
import Theorems.hex_3b.hex_d0.Thm_ReputationExit_nash_survival_upper
import Theorems.hex_c6.hex_62.Thm_ReputationExit_nash_survival_risk_dominant
import Theorems.hex_70.hex_3a.Thm_ReputationExit_regime_nash_nonempty

set_option autoImplicit false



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



namespace ReputationExit.CZMAux

open ReputationExit ReputationExit.FN22CAux MeasureTheory Set Filter Topology

/-- Tail probability `F(t) = P(θ ≥ t)`. -/
noncomputable def Fc (G : RegimeGame) (t : ℝ) : ℝ := ∫ θ in Ici t, G.p θ

/-- Limit value `W(c) = S(c)(1-κ(c))/(1-S(c))`, `S(c) = F(1/(1+c))`. -/
noncomputable def Wv (G : RegimeGame) (c : ℝ) : ℝ :=
  Fc G (1 / (1 + c)) * (1 - G.kappa c) / (1 - Fc G (1 / (1 + c)))

theorem val_bounds {S U k : ℝ} (hS0 : 0 ≤ S) (hSU : S ≤ U) (hU1 : U < 1) :
    min 0 (1 - k) * (U / (1 - U)) ≤ S * (1 - k) / (1 - 1 * S) ∧
      S * (1 - k) / (1 - 1 * S) ≤ max 0 (1 - k) * (U / (1 - U)) := by
  have e : S * (1 - k) / (1 - 1 * S) = (1 - k) * (S / (1 - S)) := by rw [one_mul]; ring
  have hs0 : 0 ≤ S / (1 - S) := div_nonneg hS0 (by linarith)
  have hsU : S / (1 - S) ≤ U / (1 - U) := gmono hSU hU1
  rw [e]
  rcases le_total 0 (1 - k) with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rw [zero_mul]; exact mul_nonneg h hs0
    · exact mul_le_mul_of_nonneg_left hsU h
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · nlinarith
    · rw [zero_mul]; nlinarith

theorem max_lip (a b : ℝ) : max 0 a ≤ max 0 b + |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;>
    first
    | (have := le_abs_self (a - b); linarith)
    | (have := abs_nonneg (a - b); linarith)

theorem main_pos (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) (c : ℝ) (hc : c ∈ G.cstarZero)
    (c' : ℝ) (hc'0 : 0 < c') (hc'm : c' ≤ G.cmax) (hκc' : G.kappa c' < 1) :
    Wv G c' ≤ max 0 (1 - G.kappa c) * (Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c)))) := by
  obtain ⟨hκc, hκm, hκ0, _⟩ := hκ
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  obtain ⟨ςn, cn, hςn, hcn, hlim⟩ := hc
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ Fc G t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous (Fc G) := tail_cont G.p hpc hpi
  have hcnI : ∀ k, cn k ∈ Icc 0 G.cmax := by
    intro k
    obtain ⟨cc, _, hcc⟩ := hcn k
    rw [← hcc]; exact cc.2
  have hcI : c ∈ Icc 0 G.cmax := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hcnI)
  set M := max 0 (1 - G.kappa c) * (Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c)))) with hM
  by_contra hcon
  push Not at hcon
  set d := Wv G c' - M with hd
  have hdpos : 0 < d := by linarith
  set θ1 : ℝ := 1 / (1 + c') with hθ1
  set k1 : ℝ := G.kappa c' with hk1
  -- lower parameter η1
  set φ : ℝ → ℝ := fun η => (1 - k1) * (Fc G (θ1 + η) / (1 - Fc G (θ1 + η))) with hφ
  have hφc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun η : ℝ => Fc G (θ1 + η)) 0 :=
      (hFc.comp (continuous_const.add continuous_id)).continuousAt
    exact continuousAt_const.mul (h1.div (continuousAt_const.sub h1)
      (by simp only [add_zero]; linarith [hFlt θ1]))
  have hφ0 : φ 0 = Wv G c' := by
    simp only [hφ, add_zero, Wv, hθ1, hk1]
    ring
  have hevφ : ∀ᶠ η in 𝓝[>] (0 : ℝ), Wv G c' - d / 3 < φ η := by
    have : ∀ᶠ η in 𝓝 (0 : ℝ), Wv G c' - d / 3 < φ η :=
      hφc.eventually (lt_mem_nhds (by rw [hφ0]; linarith))
    exact nhdsWithin_le_nhds this
  obtain ⟨η1, hη1φ, hη1pos⟩ := (hevφ.and self_mem_nhdsWithin).exists
  have hη1pos' : (0 : ℝ) < η1 := hη1pos
  -- upper parameter δ
  set ψ : ℝ → ℝ := fun δ => Fc G (1 / (1 + (c + δ)) - δ) / (1 - Fc G (1 / (1 + (c + δ)) - δ))
    with hψ
  have hψnn : ∀ δ, 0 ≤ ψ δ := fun δ => div_nonneg (hF0 _) (by linarith [hFlt (1 / (1 + (c + δ)) - δ)])
  have hψc : ContinuousAt ψ 0 := by
    have h0 : ContinuousAt (fun δ : ℝ => 1 / (1 + (c + δ)) - δ) 0 :=
      (continuousAt_const.div (continuousAt_const.add (continuousAt_const.add continuousAt_id))
        (by show (1 : ℝ) + (c + 0) ≠ 0; exact ne_of_gt (by linarith [hcI.1]))).sub continuousAt_id
    have h1 : ContinuousAt (fun δ : ℝ => Fc G (1 / (1 + (c + δ)) - δ)) 0 :=
      hFc.continuousAt.comp h0
    exact h1.div (continuousAt_const.sub h1) (by
      have := hFlt (1 / (1 + (c + 0)) - 0); linarith)
  have hψ0 : ψ 0 = Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c))) := by
    show Fc G (1 / (1 + (c + 0)) - 0) / (1 - Fc G (1 / (1 + (c + 0)) - 0)) = _
    simp only [add_zero, sub_zero]
  set B : ℝ := ψ 0 + 1 with hB
  have hBpos : 0 < B := by linarith [hψnn 0]
  set ε' : ℝ := d / (3 * B) with hε'
  have hε'pos : 0 < ε' := div_pos hdpos (by linarith)
  have hε'B : ε' * B = d / 3 := by rw [hε']; field_simp
  have hevδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (ψ δ < B ∧ max 0 (1 - G.kappa c) * ψ δ < M + d / 3) ∧
      0 < δ := by
    have a1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ψ δ < B := hψc.eventually (gt_mem_nhds (by rw [hB]; linarith))
    have a2 : ∀ᶠ δ in 𝓝 (0 : ℝ), max 0 (1 - G.kappa c) * ψ δ < M + d / 3 :=
      (continuousAt_const.mul hψc).eventually (gt_mem_nhds (by
        show max 0 (1 - G.kappa c) * ψ 0 < M + d / 3
        rw [hψ0]; linarith))
    have b : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ψ δ < B ∧ max 0 (1 - G.kappa c) * ψ δ < M + d / 3 :=
      nhdsWithin_le_nhds (a1.and a2)
    exact b.and self_mem_nhdsWithin
  obtain ⟨δ, ⟨hδB, hδM⟩, hδpos⟩ := hevδ.exists
  have hδpos' : (0 : ℝ) < δ := hδpos
  have hcs : 0 < c + δ := by linarith [hcI.1]
  -- noise thresholds
  obtain ⟨ς2, hς2, HL⟩ := ReputationExit.nash_survival_risk_dominant G hqc hpc hqpos hppos hqb
    hpb hqi hq1 hpi hc'0 hη1pos'
  obtain ⟨ς3, hς3, HU0⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc'0 one_pos
  obtain ⟨ς4, hς4, HUd⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hcs hδpos'
  set ς0 : ℝ := min (min ς1 ς2) (min ς3 ς4) with hς0
  have hς0pos : 0 < ς0 := lt_min (lt_min hς1 hς2) (lt_min hς3 hς4)
  have hς0_1 : ς0 ≤ ς1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hς0_2 : ς0 ≤ ς2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hς0_3 : ς0 ≤ ς3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hς0_4 : ς0 ≤ ς4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsurv0 : ∀ (ς : ℝ) (π : AttackProfile), 0 ≤ G.survivalProb ς π.1 := fun ς π =>
    integral_nonneg (fun θ => (hppos θ).le)
  -- eventually in n
  have hκt : Tendsto (fun k => G.kappa (cn k)) atTop (𝓝 (G.kappa c)) :=
    (hκc.continuousWithinAt hcI).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hcnI⟩)
  have e1 : ∀ᶠ k in atTop, ςn k ∈ Ioo 0 ς0 := hςn.eventually (Ioo_mem_nhdsGT hς0pos)
  have e2 : ∀ᶠ k in atTop, cn k < c + δ := hlim.eventually (gt_mem_nhds (by linarith))
  have e3 : ∀ᶠ k in atTop, |G.kappa (cn k) - G.kappa c| < ε' := by
    have := hκt.eventually (Metric.ball_mem_nhds _ hε'pos)
    exact this.mono fun k hk => by simpa [Real.dist_eq] using hk
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((e1.and e2).and e3).exists
  set ς := ςn n with hςdef
  have hςpos : 0 < ς := hn1.1
  have hA : G.Assumption3 ς := hA3 ς ⟨hn1.1, lt_of_lt_of_le hn1.2 hς0_1⟩
  obtain ⟨cc, hcc, hccv⟩ := hcn n
  have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
  let c0' : (G.fullEnv ς).C := ⟨c', ⟨hc'0.le, hc'm⟩⟩
  have hstack := hcc c0'
  -- lower bound at c'
  have hlow : φ η1 ≤ (G.fullEnv ς).lowerResp 1 c0' := by
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure c0')
    refine le_csInf ⟨_, π, hπ, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    have hL := HL ς ⟨hςpos, lt_of_lt_of_le hn1.2 hς0_2⟩ hA c0' rfl π' hπ'
    rw [tail_eq G.p hpi hp1] at hL
    have hπ'1 : π' ∈ G.nash ς (PMF.pure (⟨c', rfl⟩ : ({c'} : Set ℝ))) := by
      rw [← nash_transfer G ς c0' (⟨c', rfl⟩ : ({c'} : Set ℝ)) rfl]; exact hπ'
    have hU := HU0 ς ⟨hςpos, lt_of_lt_of_le hn1.2 hς0_3⟩ hA
      (singleton_subset_iff.2 ⟨hc'0.le, le_rfl⟩) _ π' hπ'1
    have hS1 : G.survivalProb ς π'.1 < 1 := lt_of_le_of_lt hU (hFlt _)
    show (1 - k1) * (Fc G (θ1 + η1) / (1 - Fc G (θ1 + η1))) ≤
      G.survivalProb ς π'.1 * (1 - G.kappa c') / (1 - 1 * G.survivalProb ς π'.1)
    have hle : Fc G (θ1 + η1) ≤ G.survivalProb ς π'.1 := hL
    have hg := gmono hle hS1
    have e : G.survivalProb ς π'.1 * (1 - G.kappa c') / (1 - 1 * G.survivalProb ς π'.1) =
        (1 - k1) * (G.survivalProb ς π'.1 / (1 - G.survivalProb ς π'.1)) := by
      rw [one_mul, hk1]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hg (by linarith)
  -- upper bound at cc
  set U : ℝ := Fc G (1 / (1 + (c + δ)) - δ) with hU
  have hU1 : U < 1 := hFlt _
  have hψU : ψ δ = U / (1 - U) := rfl
  have hupp : (G.fullEnv ς).lowerResp 1 cc ≤ max 0 (1 - G.kappa cc) * ψ δ := by
    have hccle : (cc : ℝ) ≤ c + δ := by rw [hccv]; exact hn2.le
    have bound : ∀ π ∈ G.nash ς (PMF.pure cc),
        min 0 (1 - G.kappa cc) * ψ δ ≤ (G.fullEnv ς).repeatedValue 1 π cc ∧
          (G.fullEnv ς).repeatedValue 1 π cc ≤ max 0 (1 - G.kappa cc) * ψ δ := by
      intro π hπ
      have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
        rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
      have hUb := HUd ς ⟨hςpos, lt_of_lt_of_le hn1.2 hς0_4⟩ hA
        (singleton_subset_iff.2 ⟨hmem.1, hccle⟩) _ π hπ1
      rw [hψU]
      exact val_bounds (hsurv0 ς π) hUb hU1
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure cc)
    have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π cc) ''
        (G.fullEnv ς).resp (PMF.pure cc)) := by
      refine ⟨min 0 (1 - G.kappa cc) * ψ δ, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      exact (bound π' hπ').1
    exact le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) (bound π hπ).2
  have hκn : |G.kappa cc - G.kappa c| < ε' := by rw [hccv]; exact hn3
  have hmx : max 0 (1 - G.kappa cc) ≤ max 0 (1 - G.kappa c) + ε' := by
    have := max_lip (1 - G.kappa cc) (1 - G.kappa c)
    have h2 : |(1 - G.kappa cc) - (1 - G.kappa c)| = |G.kappa cc - G.kappa c| := by
      rw [show (1 - G.kappa cc) - (1 - G.kappa c) = -(G.kappa cc - G.kappa c) by ring, abs_neg]
    linarith
  have hψd0 := hψnn δ
  have hfin : max 0 (1 - G.kappa cc) * ψ δ ≤ max 0 (1 - G.kappa c) * ψ δ + ε' * B := by
    have h1 : max 0 (1 - G.kappa cc) * ψ δ ≤ (max 0 (1 - G.kappa c) + ε') * ψ δ :=
      mul_le_mul_of_nonneg_right hmx hψd0
    have h2 : ε' * ψ δ ≤ ε' * B := mul_le_mul_of_nonneg_left hδB.le hε'pos.le
    nlinarith
  linarith

theorem main (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    ∀ c ∈ G.cstarZero, ∀ c' ∈ Set.Icc 0 G.cmax, Wv G c' ≤ Wv G c := by
  intro c hc c' hc'
  have hκ' := hκ
  obtain ⟨hκc, hκm, hκ0, _⟩ := hκ'
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hFpos : ∀ t, 0 < Fc G t := by
    intro t
    have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := G.p) (a := t)
      (b := t + 1) hpi.integrableOn hpi.integrableOn
    have hpos : 0 < ∫ x in t..(t + 1), G.p x :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hpc.intervalIntegrable _ _)
        (fun x _ => hppos x) (by linarith)
    have h0 : 0 ≤ ∫ θ in Ici (t + 1), G.p θ :=
      setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
    show 0 < ∫ θ in Ici t, G.p θ
    linarith
  have hFc : Continuous (Fc G) := tail_cont G.p hpc hpi
  -- positive costs with κ < 1
  have hposc : ∀ c'', 0 < c'' → c'' ≤ G.cmax → G.kappa c'' < 1 → Wv G c'' ≤ Wv G c := by
    intro c'' h0 h1 h2
    have h := main_pos G hκ ς1 hς1 hA3 c hc c'' h0 h1 h2
    have hW : 0 < Wv G c'' := by
      unfold Wv
      exact div_pos (mul_pos (hFpos _) (by linarith)) (by linarith [hFlt (1 / (1 + c''))])
    have hg : 0 ≤ Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c))) :=
      div_nonneg (hFpos _).le (by linarith [hFlt (1 / (1 + c))])
    have hmpos : 0 < max 0 (1 - G.kappa c) := by
      by_contra hn
      push Not at hn
      have : max 0 (1 - G.kappa c) * (Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c)))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hn hg
      linarith
    have h1k : 0 < 1 - G.kappa c := by
      rcases le_total 0 (1 - G.kappa c) with hk | hk
      · rw [max_eq_right hk] at hmpos; exact hmpos
      · rw [max_eq_left hk] at hmpos; exact absurd hmpos (lt_irrefl 0)
    rw [max_eq_right h1k.le] at h
    have e : Wv G c = (1 - G.kappa c) * (Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c)))) := by
      unfold Wv; ring
    rw [e]; exact h
  -- κ → 0 along 0⁺
  have hIcc : Icc 0 G.cmax ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT G.cmax_pos) Ioo_subset_Icc_self
  have hκt : Tendsto G.kappa (𝓝[>] (0 : ℝ)) (𝓝 (G.kappa 0)) :=
    (hκc.continuousWithinAt ⟨le_rfl, G.cmax_pos.le⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem hIcc)
  have hev : ∀ᶠ c'' in 𝓝[>] (0 : ℝ), c'' ∈ Ioo 0 G.cmax ∧ G.kappa c'' < 1 := by
    have a : ∀ᶠ c'' in 𝓝[>] (0 : ℝ), c'' ∈ Ioo 0 G.cmax := Ioo_mem_nhdsGT G.cmax_pos
    exact a.and (hκt.eventually (gt_mem_nhds (by rw [hκ0]; norm_num)))
  have hevW : ∀ᶠ c'' in 𝓝[>] (0 : ℝ), Wv G c'' ≤ Wv G c :=
    hev.mono fun c'' h => hposc c'' h.1.1 h.1.2.le h.2
  rcases eq_or_lt_of_le hc'.1 with h0 | h0
  · -- c' = 0: limit
    subst h0
    have hA : ContinuousAt (fun x : ℝ => Fc G (1 / (1 + x))) 0 :=
      hFc.continuousAt.comp (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by norm_num))
    have hAt : Tendsto (fun x : ℝ => Fc G (1 / (1 + x))) (𝓝[>] (0 : ℝ))
        (𝓝 (Fc G (1 / (1 + 0)))) := hA.tendsto.mono_left nhdsWithin_le_nhds
    have hWt : Tendsto (Wv G) (𝓝[>] (0 : ℝ)) (𝓝 (Wv G 0)) :=
      (hAt.mul (tendsto_const_nhds.sub hκt)).div (tendsto_const_nhds.sub hAt)
        (by linarith [hFlt (1 / (1 + 0))])
    exact le_of_tendsto hWt hevW
  · by_cases hk : G.kappa c' < 1
    · exact hposc c' h0 hc'.2 hk
    · push Not at hk
      obtain ⟨c'', h''⟩ := (hev.and hevW).exists
      have hW'' : 0 < Wv G c'' := by
        unfold Wv
        exact div_pos (mul_pos (hFpos _) (by linarith [h''.1.2])) (by linarith [hFlt (1 / (1 + c''))])
      have hW' : Wv G c' ≤ 0 := by
        unfold Wv
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hFpos _).le (by linarith))
          (by linarith [hFlt (1 / (1 + c'))])
      linarith [h''.2]

end ReputationExit.CZMAux



namespace ReputationExit.LVLAux

open ReputationExit ReputationExit.FN22CAux ReputationExit.CZMAux MeasureTheory Set Filter Topology

theorem main (G : RegimeGame) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (c : ℝ) (hc0 : 0 < c) (hcm : c ≤ G.cmax) :
    Tendsto (fun ς => (G.fullEnv ς).lowerResp 1 ⟨c, ⟨hc0.le, hcm⟩⟩) (𝓝[>] 0)
      (𝓝 ((∫ θ in Set.Ici (1 / (1 + c)), G.p θ) * (1 - G.kappa c) /
        (1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ))) := by
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ Fc G t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous (Fc G) := tail_cont G.p hpc hpi
  set θc : ℝ := 1 / (1 + c) with hθc
  set k : ℝ := 1 - G.kappa c with hk
  set Wc : ℝ := Fc G θc * (1 - G.kappa c) / (1 - Fc G θc) with hWc
  have hWk : Wc = k * (Fc G θc / (1 - Fc G θc)) := by rw [hWc, hk]; ring
  change Tendsto _ _ (𝓝 Wc)
  -- the function η ↦ k * h(θc + s η)
  have hcont : ∀ s : ℝ, ContinuousAt (fun η : ℝ => k * (Fc G (θc + s * η) / (1 - Fc G (θc + s * η)))) 0 := by
    intro s
    have h1 : ContinuousAt (fun η : ℝ => Fc G (θc + s * η)) 0 :=
      (hFc.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
    exact continuousAt_const.mul (h1.div (continuousAt_const.sub h1) (by
      have := hFlt (θc + s * 0); linarith))
  have hval0 : ∀ s : ℝ, (fun η : ℝ => k * (Fc G (θc + s * η) / (1 - Fc G (θc + s * η)))) 0 = Wc := by
    intro s; simp only [mul_zero, add_zero]; rw [hWk]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ev : ∀ s : ℝ, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      |k * (Fc G (θc + s * η) / (1 - Fc G (θc + s * η))) - Wc| < ε / 2 := by
    intro s
    have := (hcont s).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    rw [hval0 s] at this
    exact nhdsWithin_le_nhds (this.mono fun η hη => by simpa [Real.dist_eq] using hη)
  obtain ⟨η, ⟨hη1, hη2⟩, hηpos⟩ := ((ev 1).and (ev (-1)) |>.and self_mem_nhdsWithin).exists
  have hηpos' : (0 : ℝ) < η := hηpos
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hη1 hη2
  obtain ⟨ς2, hς2, HL⟩ := ReputationExit.nash_survival_risk_dominant G hqc hpc hqpos hppos hqb
    hpb hqi hq1 hpi hc0 hηpos'
  obtain ⟨ς3, hς3, HU⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0 hηpos'
  have hmem : ∀ᶠ ς in 𝓝[>] (0 : ℝ), ς ∈ Set.Ioo 0 (min ς1 (min ς2 ς3)) :=
    Ioo_mem_nhdsGT (lt_min hς1 (lt_min hς2 hς3))
  refine hmem.mono fun ς hς => ?_
  have hςpos : 0 < ς := hς.1
  have hςa : ς < ς1 := lt_of_lt_of_le hς.2 (min_le_left _ _)
  have hςb : ς < ς2 := lt_of_lt_of_le hς.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hςc : ς < ς3 := lt_of_lt_of_le hς.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hA : G.Assumption3 ς := hA3 ς ⟨hςpos, hςa⟩
  let c0 : (G.fullEnv ς).C := ⟨c, ⟨hc0.le, hcm⟩⟩
  have bound : ∀ π ∈ G.nash ς (PMF.pure c0),
      |(G.fullEnv ς).repeatedValue 1 π c0 - Wc| < ε / 2 := by
    intro π hπ
    have hL := HL ς ⟨hςpos, hςb⟩ hA c0 rfl π hπ
    rw [tail_eq G.p hpi hp1] at hL
    have hπ1 : π ∈ G.nash ς (PMF.pure (⟨c, rfl⟩ : ({c} : Set ℝ))) := by
      rw [← nash_transfer G ς c0 (⟨c, rfl⟩ : ({c} : Set ℝ)) rfl]; exact hπ
    have hUb := HU ς ⟨hςpos, hςc⟩ hA (singleton_subset_iff.2 ⟨hc0.le, le_rfl⟩) _ π hπ1
    set s := G.survivalProb ς π.1 with hs
    have hs1 : s < 1 := lt_of_le_of_lt hUb (hFlt _)
    have hlo : Fc G (θc + η) ≤ s := hL
    have hhi : s ≤ Fc G (θc - η) := hUb
    have ga := gmono hlo hs1
    have gb := gmono hhi (hFlt _)
    have e : (G.fullEnv ς).repeatedValue 1 π c0 = k * (s / (1 - s)) := by
      show s * (1 - G.kappa c) / (1 - 1 * s) = k * (s / (1 - s))
      rw [one_mul, hk]; ring
    rw [e]
    set a := Fc G (θc + η) / (1 - Fc G (θc + η))
    set b := Fc G (θc - η) / (1 - Fc G (θc - η))
    set m := s / (1 - s)
    rcases le_total 0 k with hk0 | hk0
    · have h1 : k * a ≤ k * m := mul_le_mul_of_nonneg_left ga hk0
      have h2 : k * m ≤ k * b := mul_le_mul_of_nonneg_left gb hk0
      rw [abs_lt] at hη1 hη2 ⊢
      constructor <;> linarith [hη1.1, hη1.2, hη2.1, hη2.2]
    · have h1 : k * m ≤ k * a := mul_le_mul_of_nonpos_left ga hk0
      have h2 : k * b ≤ k * m := mul_le_mul_of_nonpos_left gb hk0
      rw [abs_lt] at hη1 hη2 ⊢
      constructor <;> linarith [hη1.1, hη1.2, hη2.1, hη2.2]
  obtain ⟨π0, hπ0⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
    (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure c0)
  have hlow : Wc - ε / 2 ≤ (G.fullEnv ς).lowerResp 1 c0 := by
    refine le_csInf ⟨_, π0, hπ0, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    have := bound π' hπ'
    rw [abs_lt] at this; linarith
  have hupp : (G.fullEnv ς).lowerResp 1 c0 ≤ Wc + ε / 2 := by
    have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π c0) ''
        (G.fullEnv ς).resp (PMF.pure c0)) := by
      refine ⟨Wc - ε / 2, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      have := bound π' hπ'
      rw [abs_lt] at this; linarith
    have := bound π0 hπ0
    rw [abs_lt] at this
    exact le_trans (csInf_le hbdd ⟨π0, hπ0, rfl⟩) (by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ReputationExit.LVLAux



namespace ReputationExit.SPLAux

open ReputationExit ReputationExit.FN22CAux ReputationExit.CZMAux MeasureTheory Set Filter Topology

/-- Upper bound on the lower response value from an upper bound on survival. -/
theorem resp_le (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA : G.Assumption3 ς)
    (cc : (G.fullEnv ς).C) (U : ℝ) (hU1 : U < 1)
    (hU : ∀ π ∈ G.nash ς (PMF.pure cc), G.survivalProb ς π.1 ≤ U) :
    (G.fullEnv ς).lowerResp 1 cc ≤ max 0 (1 - G.kappa cc) * (U / (1 - U)) := by
  have hppos : ∀ x, 0 < G.p x := hA.2.2.2.1
  have hsurv0 : ∀ (π : AttackProfile), 0 ≤ G.survivalProb ς π.1 := fun π =>
    integral_nonneg (fun θ => (hppos θ).le)
  have bound : ∀ π ∈ G.nash ς (PMF.pure cc),
      min 0 (1 - G.kappa cc) * (U / (1 - U)) ≤ (G.fullEnv ς).repeatedValue 1 π cc ∧
        (G.fullEnv ς).repeatedValue 1 π cc ≤ max 0 (1 - G.kappa cc) * (U / (1 - U)) := by
    intro π hπ
    exact val_bounds (hsurv0 π) (hU π hπ) hU1
  obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hς hA
    (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure cc)
  have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π cc) ''
      (G.fullEnv ς).resp (PMF.pure cc)) := by
    refine ⟨min 0 (1 - G.kappa cc) * (U / (1 - U)), ?_⟩
    rintro _ ⟨π', hπ', rfl⟩
    exact (bound π' hπ').1
  exact le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) (bound π hπ).2

theorem main (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    ∃ chat ∈ Set.Icc 0 G.cmax,
      (∀ c ∈ Set.Icc 0 G.cmax, Wv G c ≤ Wv G chat) ∧
      Tendsto (fun ς => (G.fullEnv ς).lowerStackelberg 1) (𝓝[>] 0) (𝓝 (Wv G chat)) := by
  have hκ' := hκ
  obtain ⟨hκc, hκm, hκ0, -⟩ := hκ'
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ Fc G t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous (Fc G) := tail_cont G.p hpc hpi
  have hcmax := G.cmax_pos
  have hκnn : ∀ c ∈ Icc 0 G.cmax, 0 ≤ G.kappa c := by
    intro c hc
    have := hκm.monotoneOn ⟨le_rfl, hcmax.le⟩ hc hc.1
    rw [hκ0] at this; exact this
  have hθcont : ContinuousOn (fun c : ℝ => 1 / (1 + c)) (Icc 0 G.cmax) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun c hc => ne_of_gt (by linarith [hc.1]))
  have hWc : ContinuousOn (Wv G) (Icc 0 G.cmax) := by
    have h1 : ContinuousOn (fun c => Fc G (1 / (1 + c))) (Icc 0 G.cmax) :=
      hFc.comp_continuousOn hθcont
    show ContinuousOn (fun c => Fc G (1 / (1 + c)) * (1 - G.kappa c) / (1 - Fc G (1 / (1 + c))))
      (Icc 0 G.cmax)
    exact (h1.mul (continuousOn_const.sub hκc)).div (continuousOn_const.sub h1)
      (fun c _ => by have := hFlt (1 / (1 + c)); linarith)
  obtain ⟨chat, hchat, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hcmax.le) hWc
  have hmax' : ∀ c ∈ Icc 0 G.cmax, Wv G c ≤ Wv G chat := fun c hc => hmax hc
  refine ⟨chat, hchat, hmax', ?_⟩
  have hW0 : 0 ≤ Wv G 0 := by
    unfold Wv; rw [hκ0]
    exact div_nonneg (mul_nonneg (hF0 _) (by norm_num)) (by linarith [hFlt (1 / (1 + 0))])
  have hWmax0 : 0 ≤ Wv G chat := le_trans hW0 (hmax' 0 ⟨le_rfl, hcmax.le⟩)
  -- uniform upper bound, hence bounded ranges
  obtain ⟨ςB, hςB, HB⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hcmax one_pos
  set UB := Fc G (1 / (1 + G.cmax) - 1) with hUBdef
  have hbdd : ∀ ς ∈ Ioo 0 (min ς1 ςB), BddAbove (Set.range ((G.fullEnv ς).lowerResp 1)) := by
    intro ς hς
    have hA : G.Assumption3 ς := hA3 ς ⟨hς.1, lt_of_lt_of_le hς.2 (min_le_left _ _)⟩
    refine ⟨UB / (1 - UB), ?_⟩
    rintro _ ⟨cc, rfl⟩
    have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
    have h := resp_le G hς.1 hA cc UB (hFlt _) (fun π hπ => by
      have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
        rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
      exact HB ς ⟨hς.1, lt_of_lt_of_le hς.2 (min_le_right _ _)⟩ hA
        (singleton_subset_iff.2 hmem) _ π hπ1)
    have hm : max 0 (1 - G.kappa cc) ≤ 1 := max_le zero_le_one (by linarith [hκnn cc hmem])
    have hUBnn : 0 ≤ UB / (1 - UB) := div_nonneg (hF0 _) (by linarith [hFlt (1 / (1 + G.cmax) - 1)])
    calc _ ≤ _ := h
      _ ≤ 1 * (UB / (1 - UB)) := mul_le_mul_of_nonneg_right hm hUBnn
      _ = _ := one_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- lower bound
  obtain ⟨c', hc'0, hc'm, hc'W⟩ : ∃ c', 0 < c' ∧ c' ≤ G.cmax ∧ Wv G chat - ε / 2 < Wv G c' := by
    rcases eq_or_lt_of_le hchat.1 with h0 | h0
    · subst h0
      have hcw : ContinuousWithinAt (Wv G) (Ioi 0) 0 :=
        (hWc 0 ⟨le_rfl, hcmax.le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsGT hcmax) (fun x hx => ⟨hx.1.le, hx.2.le⟩))
      have e1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), Wv G 0 - ε / 2 < Wv G x :=
        hcw.eventually (lt_mem_nhds (by linarith))
      obtain ⟨x, hx1, hx2⟩ := (e1.and (Ioo_mem_nhdsGT hcmax)).exists
      exact ⟨x, hx2.1, hx2.2.le, hx1⟩
    · exact ⟨chat, h0, hchat.2, by linarith⟩
  have hL := ReputationExit.LVLAux.main G ς1 hς1 hA3 c' hc'0 hc'm
  have hlt : Wv G c' - ε / 2 < Wv G c' := by linarith
  have eL : ∀ᶠ ς in 𝓝[>] (0 : ℝ),
      Wv G c' - ε / 2 < (G.fullEnv ς).lowerResp 1 ⟨c', ⟨hc'0.le, hc'm⟩⟩ :=
    hL.eventually (lt_mem_nhds hlt)
  -- upper bound
  have hup : ∃ ς0 > 0, ∀ ς ∈ Ioo 0 ς0,
      (G.fullEnv ς).lowerStackelberg 1 ≤ Wv G chat + ε / 2 := by
    by_contra hcon
    push Not at hcon
    have hn : ∀ n : ℕ, ∃ ς ∈ Ioo (0 : ℝ) (min (min ς1 ςB) (1 / ((n : ℝ) + 1))),
        Wv G chat + ε / 2 < (G.fullEnv ς).lowerStackelberg 1 := fun n =>
      hcon _ (lt_min (lt_min hς1 hςB) (by positivity))
    choose ςn hςn hVn using hn
    have hcn : ∀ n, ∃ cc : (G.fullEnv (ςn n)).C,
        Wv G chat + ε / 2 < (G.fullEnv (ςn n)).lowerResp 1 cc := by
      intro n
      have hne : (Set.range ((G.fullEnv (ςn n)).lowerResp 1)).Nonempty :=
        ⟨_, (G.fullEnv (ςn n)).zero, rfl⟩
      obtain ⟨_, ⟨cc, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne (hVn n)
      exact ⟨cc, h⟩
    choose cn hcnV using hcn
    set cr : ℕ → ℝ := fun n => (cn n : ℝ) with hcr
    have hcnI : ∀ n, cr n ∈ Icc 0 G.cmax := fun n => (cn n).2
    obtain ⟨cb, hcb, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hcnI
    have hT : max 0 (1 - G.kappa cb) * (Fc G (1 / (1 + cb)) / (1 - Fc G (1 / (1 + cb))))
        ≤ Wv G chat := by
      rcases le_total 0 (1 - G.kappa cb) with h | h
      · rw [max_eq_right h]
        have : Wv G cb = (1 - G.kappa cb) * (Fc G (1 / (1 + cb)) / (1 - Fc G (1 / (1 + cb)))) := by
          unfold Wv; ring
        rw [← this]; exact hmax' cb hcb
      · rw [max_eq_left h, zero_mul]; exact hWmax0
    set ψ : ℝ → ℝ := fun δ => Fc G (1 / (1 + (cb + δ)) - δ) / (1 - Fc G (1 / (1 + (cb + δ)) - δ))
      with hψ
    have hψnn : ∀ δ, 0 ≤ ψ δ := fun δ =>
      div_nonneg (hF0 _) (by linarith [hFlt (1 / (1 + (cb + δ)) - δ)])
    have hψc : ContinuousAt ψ 0 := by
      have h0 : ContinuousAt (fun δ : ℝ => 1 / (1 + (cb + δ)) - δ) 0 :=
        (continuousAt_const.div (continuousAt_const.add (continuousAt_const.add continuousAt_id))
          (by show (1 : ℝ) + (cb + 0) ≠ 0; exact ne_of_gt (by linarith [hcb.1]))).sub
          continuousAt_id
      have h1 : ContinuousAt (fun δ : ℝ => Fc G (1 / (1 + (cb + δ)) - δ)) 0 :=
        hFc.continuousAt.comp h0
      exact h1.div (continuousAt_const.sub h1) (by
        have := hFlt (1 / (1 + (cb + 0)) - 0); linarith)
    have hψ0 : ψ 0 = Fc G (1 / (1 + cb)) / (1 - Fc G (1 / (1 + cb))) := by
      show Fc G (1 / (1 + (cb + 0)) - 0) / (1 - Fc G (1 / (1 + (cb + 0)) - 0)) = _
      simp only [add_zero, sub_zero]
    set B : ℝ := ψ 0 + 1 with hB
    have hBpos : 0 < B := by linarith [hψnn 0]
    set ε' : ℝ := ε / (6 * B) with hε'
    have hε'pos : 0 < ε' := div_pos hε (by linarith)
    have hε'B : ε' * B = ε / 6 := by rw [hε']; field_simp
    set M0 : ℝ := max 0 (1 - G.kappa cb) with hM0
    have hevδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (ψ δ < B ∧ M0 * ψ δ < M0 * ψ 0 + ε / 6) ∧ 0 < δ := by
      have a1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ψ δ < B := hψc.eventually (gt_mem_nhds (by rw [hB]; linarith))
      have a2 : ∀ᶠ δ in 𝓝 (0 : ℝ), M0 * ψ δ < M0 * ψ 0 + ε / 6 :=
        (continuousAt_const.mul hψc).eventually (gt_mem_nhds (by show M0 * ψ 0 < M0 * ψ 0 + ε / 6; linarith))
      have b : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ψ δ < B ∧ M0 * ψ δ < M0 * ψ 0 + ε / 6 :=
        nhdsWithin_le_nhds (a1.and a2)
      exact b.and self_mem_nhdsWithin
    obtain ⟨δ, ⟨hδB, hδM⟩, hδpos⟩ := hevδ.exists
    have hδpos' : (0 : ℝ) < δ := hδpos
    have hcs : 0 < cb + δ := by linarith [hcb.1]
    obtain ⟨ς4, hς4, HUd⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
      hqi hq1 hpi hcs hδpos'
    have hς0 : Tendsto ςn atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (hςn n).1.le)
        (fun n => le_trans (hςn n).2.le (min_le_right _ _)) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hκt : Tendsto (fun k => G.kappa ((cr ∘ φ) k)) atTop (𝓝 (G.kappa cb)) :=
      (hκc.continuousWithinAt hcb).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k => hcnI (φ k)⟩)
    have e1 : ∀ᶠ k in atTop, ςn (φ k) < ς4 :=
      (hς0.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hς4)
    have e2 : ∀ᶠ k in atTop, (cr ∘ φ) k < cb + δ :=
      hlim.eventually (gt_mem_nhds (by linarith))
    have e3 : ∀ᶠ k in atTop, |G.kappa ((cr ∘ φ) k) - G.kappa cb| < ε' := by
      have := hκt.eventually (Metric.ball_mem_nhds _ hε'pos)
      exact this.mono fun k hk => by simpa [Real.dist_eq] using hk
    obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((e1.and e2).and e3).exists
    set m := φ n with hm
    set ς := ςn m with hςdef
    have hςpos : 0 < ς := (hςn m).1
    have hςlt : ς < min ς1 ςB := lt_of_lt_of_le (hςn m).2 (min_le_left _ _)
    have hA : G.Assumption3 ς := hA3 ς ⟨hςpos, lt_of_lt_of_le hςlt (min_le_left _ _)⟩
    set cc := cn m with hccdef
    have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
    have hccle : (cc : ℝ) ≤ cb + δ := hn2.le
    set U : ℝ := Fc G (1 / (1 + (cb + δ)) - δ) with hU
    have hψU : ψ δ = U / (1 - U) := rfl
    have hupp := resp_le G hςpos hA cc U (hFlt _) (fun π hπ => by
      have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
        rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
      exact HUd ς ⟨hςpos, hn1⟩ hA (singleton_subset_iff.2 ⟨hmem.1, hccle⟩) _ π hπ1)
    rw [← hψU] at hupp
    have hmx : max 0 (1 - G.kappa cc) ≤ M0 + ε' := by
      have := max_lip (1 - G.kappa cc) (1 - G.kappa cb)
      have h2 : |(1 - G.kappa cc) - (1 - G.kappa cb)| = |G.kappa cc - G.kappa cb| := by
        rw [show (1 - G.kappa cc) - (1 - G.kappa cb) = -(G.kappa cc - G.kappa cb) by ring, abs_neg]
      have h3 : |G.kappa cc - G.kappa cb| < ε' := hn3
      linarith
    have hfin : max 0 (1 - G.kappa cc) * ψ δ ≤ M0 * ψ δ + ε' * B := by
      have h1 : max 0 (1 - G.kappa cc) * ψ δ ≤ (M0 + ε') * ψ δ :=
        mul_le_mul_of_nonneg_right hmx (hψnn δ)
      have h2 : ε' * ψ δ ≤ ε' * B := mul_le_mul_of_nonneg_left hδB.le hε'pos.le
      nlinarith
    have hV := hcnV m
    rw [hψ0] at hδM
    linarith
  obtain ⟨ς0, hς0, hU⟩ := hup
  have e2 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), ς ∈ Ioo 0 (min ς0 (min ς1 ςB)) :=
    Ioo_mem_nhdsGT (lt_min hς0 (lt_min hς1 hςB))
  filter_upwards [eL, e2] with ς h1 h2
  have hb := hbdd ς ⟨h2.1, lt_of_lt_of_le h2.2 (min_le_right _ _)⟩
  have hle : (G.fullEnv ς).lowerResp 1 ⟨c', ⟨hc'0.le, hc'm⟩⟩ ≤ (G.fullEnv ς).lowerStackelberg 1 :=
    le_csSup hb ⟨_, rfl⟩
  have hu := hU ς ⟨h2.1, lt_of_lt_of_le h2.2 (min_le_left _ _)⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ReputationExit.SPLAux


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    let W : ℝ → ℝ := fun c => (∫ θ in Set.Ici (1 / (1 + c)), G.p θ) * (1 - G.kappa c) /
      (1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ)
    ∃ chat ∈ Set.Icc 0 G.cmax, (∀ c ∈ Set.Icc 0 G.cmax, W c ≤ W chat) ∧
      Tendsto (fun ς => (G.fullEnv ς).lowerStackelberg 1) (𝓝[>] 0) (𝓝 (W chat)) := by
  intro W
  exact ReputationExit.SPLAux.main G hκ ς1 hς1 hA3
