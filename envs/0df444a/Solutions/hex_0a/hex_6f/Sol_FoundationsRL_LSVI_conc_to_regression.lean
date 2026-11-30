-- Prove2me | solution 1 for FoundationsRL.LSVI.conc_to_regression
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:42:53.82005+00:00
-- url     : https://prove2.me/submissions/081df958-6d32-4ac3-add8-f088b9ba5f93

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux
import Theorems.hex_f2.hex_c4.Thm_FoundationsRL_LSVI_lemma_25
import Theorems.hex_e2.hex_fe.Thm_FoundationsRL_LSVI_step_optimism

open MeasureTheory ProbabilityTheory Matrix
open FoundationsRL.LSVI

lemma CR_symm_dot {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : Vᵀ = V) (v w : Fin d → ℝ) :
    v ⬝ᵥ V *ᵥ w = w ⬝ᵥ V *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hV, dotProduct_comm]

lemma CR_cs_psd {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef) (p q : Fin d → ℝ) :
    (p ⬝ᵥ V *ᵥ q) ^ 2 ≤ (p ⬝ᵥ V *ᵥ p) * (q ⬝ᵥ V *ᵥ q) := by
  have hT : Vᵀ = V := by
    have := hV.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hnn : ∀ v : Fin d → ℝ, 0 ≤ v ⬝ᵥ V *ᵥ v := fun v => by
    simpa using hV.dotProduct_mulVec_nonneg v
  have h : ∀ τ : ℝ, 0 ≤ (q ⬝ᵥ V *ᵥ q) * (τ * τ) + (2 * (p ⬝ᵥ V *ᵥ q)) * τ + (p ⬝ᵥ V *ᵥ p) := by
    intro τ
    have := hnn (p + τ • q)
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, CR_symm_dot hT q p] at this
    simp only [smul_eq_mul] at this
    nlinarith [this]
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith [this]

lemma CR_gram_psd {S A : Type*} {d : ℕ} (φ : S → A → EuclideanSpace ℝ (Fin d))
    (xs : ℕ → ℕ → S) (as : ℕ → ℕ → A) (k h : ℕ) :
    (∑ τ ∈ Finset.Ico 1 k, vecMulVec (WithLp.ofLp (φ (xs τ h) (as τ h)))
      (WithLp.ofLp (φ (xs τ h) (as τ h)))).PosSemidef := by
  refine posSemidef_sum _ fun τ _ => ?_
  have hh := posSemidef_vecMulVec_self_star (WithLp.ofLp (φ (xs τ h) (as τ h)))
  rwa [star_trivial] at hh

lemma CR_gram_pd {S A : Type*} {d : ℕ} (φ : S → A → EuclideanSpace ℝ (Fin d))
    (xs : ℕ → ℕ → S) (as : ℕ → ℕ → A) (k h : ℕ) : (FoundationsRL.LSVI.gram φ xs as k h).PosDef := by
  unfold FoundationsRL.LSVI.gram
  rw [add_comm]
  exact PosDef.one.add_posSemidef (CR_gram_psd φ xs as k h)

lemma CR_gram_low {S A : Type*} {d : ℕ} (φ : S → A → EuclideanSpace ℝ (Fin d))
    (xs : ℕ → ℕ → S) (as : ℕ → ℕ → A) (k h : ℕ) (u : Fin d → ℝ) :
    u ⬝ᵥ u ≤ u ⬝ᵥ FoundationsRL.LSVI.gram φ xs as k h *ᵥ u := by
  unfold FoundationsRL.LSVI.gram
  rw [add_mulVec, one_mulVec, dotProduct_add]
  have := (CR_gram_psd φ xs as k h).dotProduct_mulVec_nonneg u
  rw [star_trivial] at this
  linarith

lemma CR_inv_bound {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (hlow : ∀ u : Fin d → ℝ, u ⬝ᵥ u ≤ u ⬝ᵥ V *ᵥ u) (x : Fin d → ℝ) :
    x ⬝ᵥ V⁻¹ *ᵥ x ≤ x ⬝ᵥ x := by
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  set u := V⁻¹ *ᵥ x with hu
  have hx : x = V *ᵥ u := by rw [hu, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hq : x ⬝ᵥ u = u ⬝ᵥ V *ᵥ u := by rw [← hx, dotProduct_comm]
  have hlow' := hlow u
  have hcs := CR_cs_psd (PosSemidef.one (n := Fin d) (R := ℝ)) x u
  simp only [one_mulVec] at hcs
  have huu : 0 ≤ u ⬝ᵥ u := by
    have := (PosSemidef.one (n := Fin d) (R := ℝ)).dotProduct_mulVec_nonneg u
    simpa using this
  have hxx : 0 ≤ x ⬝ᵥ x := by
    have := (PosSemidef.one (n := Fin d) (R := ℝ)).dotProduct_mulVec_nonneg x
    simpa using this
  rw [← hq] at hlow'
  have hq0 : 0 ≤ x ⬝ᵥ u := le_trans huu hlow'
  have h1 : (x ⬝ᵥ u) * (x ⬝ᵥ u) ≤ (x ⬝ᵥ x) * (x ⬝ᵥ u) := by
    nlinarith [mul_le_mul_of_nonneg_left hlow' hxx]
  rcases eq_or_lt_of_le hq0 with h | h
  · rw [← h]; exact hxx
  · exact le_of_mul_le_mul_right h1 h

lemma CR_inv_entry {S A : Type*} {d : ℕ} (φ : S → A → EuclideanSpace ℝ (Fin d))
    (xs : ℕ → ℕ → S) (as : ℕ → ℕ → A) (k h : ℕ) (i j : Fin d) :
    |(FoundationsRL.LSVI.gram φ xs as k h)⁻¹ i j| ≤ 1 := by
  have hpd := CR_gram_pd φ xs as k h
  have hpsd := hpd.inv.posSemidef
  have he : ∀ a b : Fin d, (Pi.single a 1 : Fin d → ℝ) ⬝ᵥ
      (FoundationsRL.LSVI.gram φ xs as k h)⁻¹ *ᵥ (Pi.single b 1 : Fin d → ℝ) = (FoundationsRL.LSVI.gram φ xs as k h)⁻¹ a b := by
    intro a b; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hs : ∀ a : Fin d, (Pi.single a 1 : Fin d → ℝ) ⬝ᵥ (Pi.single a 1 : Fin d → ℝ) = 1 := by
    intro a; simp [dotProduct, Pi.single_apply]
  have hcs := CR_cs_psd hpsd (Pi.single i 1) (Pi.single j 1)
  have hii := CR_inv_bound hpd (CR_gram_low φ xs as k h) (Pi.single i 1)
  have hjj := CR_inv_bound hpd (CR_gram_low φ xs as k h) (Pi.single j 1)
  have hi0 : 0 ≤ (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ (FoundationsRL.LSVI.gram φ xs as k h)⁻¹ *ᵥ Pi.single i 1 := by
    simpa using hpsd.dotProduct_mulVec_nonneg (Pi.single i 1)
  have hj0 : 0 ≤ (Pi.single j 1 : Fin d → ℝ) ⬝ᵥ (FoundationsRL.LSVI.gram φ xs as k h)⁻¹ *ᵥ Pi.single j 1 := by
    simpa using hpsd.dotProduct_mulVec_nonneg (Pi.single j 1)
  rw [he, he, he] at hcs
  rw [he, hs] at hii
  rw [he, hs] at hjj
  rw [he] at hi0 hj0
  have hsq : ((FoundationsRL.LSVI.gram φ xs as k h)⁻¹ i j) ^ 2 ≤ 1 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith

lemma CR_meanReward_nonneg {S A : Type*} {d H : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ) (h : ℕ)
    (hh : h ∈ Finset.Icc 1 H) (x : S) (b : A) : 0 ≤ M.meanReward h x b := by
  unfold EpisodicMDP.meanReward
  apply integral_nonneg_of_ae
  have h0 := hM.reward_mem h hh x b
  rw [Filter.EventuallyLE, ae_iff]
  refine measure_mono_null (fun y hy => ?_) h0
  have hy' : y < 0 := by simpa using hy
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or]
  left; linarith

lemma CR_Qstar_nonneg {S A : Type*} {d H : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ) :
    ∀ k h : ℕ, H + 1 - h = k → 1 ≤ h → ∀ x b, 0 ≤ M.Qstar H h x b := by
  intro k
  induction k with
  | zero =>
    intro h hk _ x b
    rw [EpisodicMDP.Qstar, if_neg (by omega)]
  | succ k ih =>
    intro h hk h1 x b
    rw [EpisodicMDP.Qstar]
    split_ifs with hle
    · unfold EpisodicMDP.bellman EpisodicMDP.backup
      have := CR_meanReward_nonneg M ϕ hM h (Finset.mem_Icc.2 ⟨h1, hle⟩) x b
      have h2 : 0 ≤ ∑' s', (M.P h x b s').toReal * ⨆ a', M.Qstar H (h + 1) s' a' :=
        tsum_nonneg fun s' => mul_nonneg ENNReal.toReal_nonneg
          (Real.iSup_nonneg fun a' => ih (h + 1) (by omega) (by omega) s' a')
      linarith
    · exact le_rfl

theorem solution {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ) (R B : ℝ) (hB : 0 ≤ B)
    (hR : 4 * B + 16 * d ≤ R) (s : ℕ → ℕ → S) (r : ℕ → ℕ → ℝ)
    (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → A)
    (htr : IsLSVITrace ϕ R (2 * Real.sqrt d) H T s r θhat pol)
    (hconc : ConcEvent M ϕ H T s r (fun j k => pol j k (s j k)) R B) :
    ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
      ∑ i ∈ Finset.Ico 1 t,
          (inner ℝ (ϕ (s i h) (pol i h (s i h))) (θhat t h) -
            M.bellman h (Qbar ϕ R H s (fun j k => pol j k (s j k)) θhat t (h + 1))
              (s i h) (pol i h (s i h))) ^ 2 ≤ 4 * B := by
  set a : ℕ → ℕ → A := fun j k => pol j k (s j k) with ha
  have hR0 : 0 ≤ R := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _

  have step : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
      (∀ x b, M.Qstar H (h + 1) x b ≤ Qbar ϕ R H s a θhat t (h + 1) x b) →
      ∑ i ∈ Finset.Ico 1 t,
          (inner ℝ (ϕ (s i h) (a i h)) (θhat t h) -
            M.bellman h (Qbar ϕ R H s a θhat t (h + 1)) (s i h) (a i h)) ^ 2 ≤ 4 * B := by
    intro t ht h hh hopt
    obtain ⟨hh1, hhH⟩ := Finset.mem_Icc.1 hh
    set Q := Qbar ϕ R H s a θhat t (h + 1) with hQ
    have hQnn : ∀ x b, 0 ≤ Q x b := fun x b =>
      le_trans (CR_Qstar_nonneg M ϕ hM _ (h + 1) rfl (by omega) x b) (hopt x b)
    have hQ1 : ∀ x b, Q x b ≤ 1 := by
      intro x b
      rw [hQ]; unfold Qbar
      split_ifs
      · exact min_le_right _ _
      · exact zero_le_one
    let _ : MeasurableSpace A := ⊤
    obtain ⟨θs, hθs, hθsn⟩ := (lemma_25 M ϕ hM).2.2 h hh Q (fun x b => ⟨hQnn x b, hQ1 x b⟩)
    set V : S → ℝ := fun y => ⨆ b, Q y b with hV
    have htrh := htr t ht h hh
    obtain ⟨hball, hmin, -⟩ := htrh
    have hθn : ‖θhat t h‖ ≤ 2 * Real.sqrt d := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball

    obtain ⟨θ', Λ, hθ', hΛ, hnoise⟩ : ∃ θ' : EuclideanSpace ℝ (Fin d),
        ∃ Λ : Matrix (Fin d) (Fin d) ℝ, ‖θ'‖ ≤ 2 * Real.sqrt d ∧ (∀ i j, |Λ i j| ≤ R) ∧
        ∀ i, noise M H s r a (vfun ϕ θ' Λ) i h =
          r i h + V (s i (h + 1)) - inner ℝ (ϕ (s i h) (a i h)) θs := by
      by_cases hlt : h < H
      · refine ⟨θhat t (h + 1), R • (FoundationsRL.LSVI.gram ϕ s a t (h + 1))⁻¹, ?_, ?_, ?_⟩
        · have := (htr t ht (h + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1
          simpa [Metric.mem_closedBall, dist_zero_right] using this
        · intro i j
          rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hR0]
          exact mul_le_of_le_one_right hR0 (CR_inv_entry ϕ s a t (h + 1) i j)
        · have hVeq : vfun ϕ (θhat t (h + 1)) (R • (FoundationsRL.LSVI.gram ϕ s a t (h + 1))⁻¹) = V := by
            funext y
            unfold vfun
            rw [hV]
            apply congrArg
            funext b
            have hQyb : Q y b = min (inner ℝ (ϕ y b) (θhat t (h + 1)) +
                Real.sqrt R * ellNorm (FoundationsRL.LSVI.gram ϕ s a t (h + 1)) (ϕ y b)) 1 := by
              rw [hQ]; unfold Qbar; rw [if_pos ⟨by omega, by omega⟩]
            have hsq : Real.sqrt (WithLp.ofLp (ϕ y b) ⬝ᵥ
                ((R • (FoundationsRL.LSVI.gram ϕ s a t (h + 1))⁻¹) *ᵥ WithLp.ofLp (ϕ y b))) =
                Real.sqrt R * ellNorm (FoundationsRL.LSVI.gram ϕ s a t (h + 1)) (ϕ y b) := by
              unfold ellNorm
              rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Real.sqrt_mul hR0]
            rw [hsq]
            unfold clip01
            rw [← hQyb]
            exact max_eq_right (hQnn y b)
          intro i
          unfold noise
          rw [if_pos hlt, hVeq]
          have hb := hθs (s i h) (a i h)
          unfold EpisodicMDP.bellman EpisodicMDP.backup at hb
          rw [← hb]
          ring
      · have hHh : h = H := by omega
        refine ⟨0, 0, by simp [hsd], fun i j => by simp [hR0], ?_⟩
        intro i
        unfold noise
        rw [if_neg hlt]
        have hQ0 : Q = fun _ _ => 0 := by
          funext x b; rw [hQ]; unfold Qbar; rw [if_neg (by omega)]
        have hV0 : V = fun _ => 0 := by
          funext y; rw [hV, hQ0]; exact Real.iSup_const_zero
        have hb := hθs (s i h) (a i h)
        rw [hQ0] at hb
        unfold EpisodicMDP.bellman EpisodicMDP.backup at hb
        simp only [Real.iSup_const_zero, mul_zero, tsum_zero, add_zero] at hb
        rw [hV0, ← hb]
        ring

    set Δ := θhat t h - θs with hΔ
    have hΔn : ‖Δ‖ ≤ 4 * Real.sqrt d := by
      calc ‖Δ‖ ≤ ‖θhat t h‖ + ‖θs‖ := norm_sub_le _ _
        _ ≤ 4 * Real.sqrt d := by linarith
    have hc := hconc t ht h hh θ' hθ' Λ hΛ Δ hΔn
    set u : ℕ → ℝ := fun i => inner ℝ (ϕ (s i h) (a i h)) Δ with hu
    set η : ℕ → ℝ := fun i => noise M H s r a (vfun ϕ θ' Λ) i h with hη

    have hmin' := hmin θs (by simpa [Metric.mem_closedBall, dist_zero_right] using hθsn)
    unfold lsLoss at hmin'
    have e1 : ∀ i, inner ℝ (ϕ (s i h) (a i h)) (θhat t h) - r i h -
        (⨆ b, Qbar ϕ R H s a θhat t (h + 1) (s i (h + 1)) b) = u i - η i := by
      intro i
      have := hnoise i
      simp only [hu, hη, hΔ, inner_sub_right]
      rw [this]
      ring
    have e2 : ∀ i, inner ℝ (ϕ (s i h) (a i h)) θs - r i h -
        (⨆ b, Qbar ϕ R H s a θhat t (h + 1) (s i (h + 1)) b) = - η i := by
      intro i
      have := hnoise i
      simp only [hη]
      rw [this]
      ring
    have hmin2 : ∑ i ∈ Finset.Ico 1 t, (u i - η i) ^ 2 ≤ ∑ i ∈ Finset.Ico 1 t, (-η i) ^ 2 := by
      calc ∑ i ∈ Finset.Ico 1 t, (u i - η i) ^ 2 = _ :=
            Finset.sum_congr rfl (fun i _ => (congrArg (· ^ 2) (e1 i)).symm)
        _ ≤ _ := hmin'
        _ = _ := Finset.sum_congr rfl (fun i _ => congrArg (· ^ 2) (e2 i))
    have hbasic : ∑ i ∈ Finset.Ico 1 t, u i ^ 2 ≤ 2 * ∑ i ∈ Finset.Ico 1 t, η i * u i := by
      have hexp : ∑ i ∈ Finset.Ico 1 t, (u i - η i) ^ 2 - ∑ i ∈ Finset.Ico 1 t, (-η i) ^ 2 =
          ∑ i ∈ Finset.Ico 1 t, u i ^ 2 - 2 * ∑ i ∈ Finset.Ico 1 t, η i * u i := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      linarith
    have hc' : ∑ i ∈ Finset.Ico 1 t, η i * u i ≤
        (1 / 4) * ∑ i ∈ Finset.Ico 1 t, u i ^ 2 + B := hc
    have hfin : ∑ i ∈ Finset.Ico 1 t, u i ^ 2 ≤ 4 * B := by linarith
    have e3 : ∀ i, inner ℝ (ϕ (s i h) (a i h)) (θhat t h) - M.bellman h Q (s i h) (a i h) =
        u i := by
      intro i; rw [hθs, hu, hΔ]; simp only [inner_sub_right]
    simp only [e3]
    exact hfin

  intro t ht
  have opt : ∀ k : ℕ, k ≤ H → ∀ x b,
      M.Qstar H (H + 1 - k) x b ≤ Qbar ϕ R H s a θhat t (H + 1 - k) x b := by
    intro k
    induction k with
    | zero =>
      intro _ x b
      rw [EpisodicMDP.Qstar, if_neg (by omega)]
      unfold Qbar; rw [if_neg (by omega)]
    | succ k ih =>
      intro hk x b
      have hh : H - k ∈ Finset.Icc 1 H := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hopt : ∀ x b, M.Qstar H (H - k + 1) x b ≤ Qbar ϕ R H s a θhat t (H - k + 1) x b := by
        have e : H - k + 1 = H + 1 - k := by omega
        rw [e]; exact ih (by omega)
      have hθn : ‖θhat t (H - k)‖ ≤ 2 * Real.sqrt d := by
        have := (htr t ht (H - k) hh).1
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      have hst := step_optimism M ϕ hM R (4 * B) hR0 s a θhat t (H - k) hh hθn hopt
        (step t ht (H - k) hh hopt)
      have e : H + 1 - (k + 1) = H - k := by omega
      rw [e]
      exact hst.2 hR x b
  intro h hh
  obtain ⟨hh1, hhH⟩ := Finset.mem_Icc.1 hh
  have hopt : ∀ x b, M.Qstar H (h + 1) x b ≤ Qbar ϕ R H s a θhat t (h + 1) x b := by
    have e : h + 1 = H + 1 - (H - h) := by omega
    rw [e]; exact opt (H - h) (by omega)
  exact step t ht h hh hopt
