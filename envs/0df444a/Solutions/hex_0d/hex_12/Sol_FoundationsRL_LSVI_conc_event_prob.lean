-- Prove2me | solution 1 for FoundationsRL.LSVI.conc_event_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:50:18.168218+00:00
-- url     : https://prove2.me/submissions/0e039036-257b-4c41-8c04-8ba892951eb7

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux
import Theorems.hex_b0.hex_c9.Thm_FoundationsRL_LSVI_supermart_tail
import Theorems.hex_c8.hex_9b.Thm_FoundationsRL_LSVI_run_reward_facts
import Theorems.hex_ac.hex_13.Thm_FoundationsRL_LSVI_run_trans_facts
import Theorems.hex_9c.hex_e0.Thm_FoundationsRL_LSVI_cover_nets

open MeasureTheory ProbabilityTheory FoundationsRL.LSVI

universe u v w

lemma CE_clip01_mem (x : ℝ) : clip01 x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clip01
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma CE_vfun_mem {S A : Type*} {d : ℕ} (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (Λ : Matrix (Fin d) (Fin d) ℝ) (x : S) :
    vfun ϕ θ Λ x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold vfun
  exact ⟨Real.iSup_nonneg (fun b => (CE_clip01_mem _).1),
    Real.iSup_le (fun b => (CE_clip01_mem _).2) zero_le_one⟩

lemma CE_pmf_summable {S : Type*} (p : PMF S) : Summable (fun y => (p y).toReal) :=
  ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)

lemma CE_pmf_tsum_toReal {S : Type*} (p : PMF S) : ∑' y, (p y).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun y => p.apply_ne_top y), p.tsum_coe]; simp

lemma CE_pmf_summable_mul {S : Type*} (p : PMF S) (f : S → ℝ) (C : ℝ)
    (hf : ∀ y, |f y| ≤ C) : Summable (fun y => (p y).toReal * f y) :=
  Summable.of_norm_bounded ((CE_pmf_summable p).mul_right C) (fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf y) ENNReal.toReal_nonneg)

lemma CE_pmf_tsum_abs_le {S : Type*} (p : PMF S) (f : S → ℝ) (C : ℝ)
    (hf : ∀ y, |f y| ≤ C) : |∑' y, (p y).toReal * f y| ≤ C := by
  have hs := CE_pmf_summable_mul p f C hf
  have hs' : Summable (fun y => (p y).toReal * C) := (CE_pmf_summable p).mul_right C
  have h1 : ‖∑' y, (p y).toReal * f y‖ ≤ ∑' y, ‖(p y).toReal * f y‖ :=
    norm_tsum_le_tsum_norm hs.norm
  have h2 : ∑' y, ‖(p y).toReal * f y‖ ≤ ∑' y, (p y).toReal * C := by
    refine Summable.tsum_le_tsum (fun y => ?_) hs.norm hs'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf y) ENNReal.toReal_nonneg
  rw [tsum_mul_right, CE_pmf_tsum_toReal, one_mul] at h2
  rw [Real.norm_eq_abs] at h1
  linarith

lemma CE_pmf_tsum_mem {S : Type*} (p : PMF S) (f : S → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) : ∑' y, (p y).toReal * f y ∈ Set.Icc (0 : ℝ) 1 := by
  have hb : ∀ y, |f y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hf y).1], (hf y).2⟩
  have hs := CE_pmf_summable_mul p f 1 hb
  refine ⟨tsum_nonneg (fun y => mul_nonneg ENNReal.toReal_nonneg (hf y).1), ?_⟩
  have := Summable.tsum_le_tsum (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf y).2)
    hs (CE_pmf_summable p)
  rwa [CE_pmf_tsum_toReal] at this

lemma CE_mul_le_of_abs {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : a * b ≤ A * B := by
  calc a * b ≤ |a * b| := le_abs_self _
    _ = |a| * |b| := abs_mul _ _
    _ ≤ A * B := mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)

lemma CE_noise_abs_le {S A : Type*} (M : EpisodicMDP S A) (H : ℕ) (s : ℕ → ℕ → S)
    (r : ℕ → ℕ → ℝ) (a : ℕ → ℕ → A) (V : S → ℝ) (i h : ℕ)
    (hr : r i h ∈ Set.Icc (0 : ℝ) 1) (hm : M.meanReward h (s i h) (a i h) ∈ Set.Icc (0 : ℝ) 1)
    (hV : ∀ x, V x ∈ Set.Icc (0 : ℝ) 1) :
    |noise M H s r a V i h| ≤ 2 := by
  unfold noise
  have hP := CE_pmf_tsum_mem (M.P h (s i h) (a i h)) V hV
  have hV1 := hV (s i (h + 1))
  split_ifs
  · rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hm.1, hm.2, hP.1, hP.2, hV1.1, hV1.2]
  · rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hm.1, hm.2]

lemma CE_noise_diff {S A : Type*} (M : EpisodicMDP S A) (H : ℕ) (s : ℕ → ℕ → S)
    (r : ℕ → ℕ → ℝ) (a : ℕ → ℕ → A) (V V' : S → ℝ) (i h : ℕ) (ε : ℝ)
    (hV : ∀ x, |V x| ≤ 1) (hV' : ∀ x, |V' x| ≤ 1) (hε : ∀ x, |V x - V' x| ≤ ε) :
    |noise M H s r a V i h - noise M H s r a V' i h| ≤ 2 * ε := by
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε (s i h))
  unfold noise
  split_ifs
  · have hs1 := CE_pmf_summable_mul (M.P h (s i h) (a i h)) V 1 hV
    have hs2 := CE_pmf_summable_mul (M.P h (s i h) (a i h)) V' 1 hV'
    have e : (∑' y, (M.P h (s i h) (a i h) y).toReal * V y) -
        ∑' y, (M.P h (s i h) (a i h) y).toReal * V' y =
        ∑' y, (M.P h (s i h) (a i h) y).toReal * (V y - V' y) := by
      rw [← hs1.tsum_sub hs2]; congr 1; ext y; ring
    have hb := CE_pmf_tsum_abs_le (M.P h (s i h) (a i h)) (fun y => V y - V' y) ε hε
    have h1 := hε (s i (h + 1))
    have : r i h - M.meanReward h (s i h) (a i h) +
        (V (s i (h + 1)) - ∑' y, (M.P h (s i h) (a i h) y).toReal * V y) -
        (r i h - M.meanReward h (s i h) (a i h) +
        (V' (s i (h + 1)) - ∑' y, (M.P h (s i h) (a i h) y).toReal * V' y)) =
        (V (s i (h + 1)) - V' (s i (h + 1))) -
        ((∑' y, (M.P h (s i h) (a i h) y).toReal * V y) -
        ∑' y, (M.P h (s i h) (a i h) y).toReal * V' y) := by ring
    rw [this, e]
    calc _ ≤ |V (s i (h + 1)) - V' (s i (h + 1))| +
          |∑' y, (M.P h (s i h) (a i h) y).toReal * (V y - V' y)| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  · simp; linarith

lemma CE_det {S A : Type*} {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hd : 1 ≤ d) (hϕ : ∀ x b, ‖ϕ x b‖ ≤ 1)
    (s : ℕ → ℕ → S) (r : ℕ → ℕ → ℝ) (a : ℕ → ℕ → A) (Rc B ℓ : ℝ)
    (hr : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, r t h ∈ Set.Icc (0 : ℝ) 1)
    (hmr : ∀ h ∈ Finset.Icc 1 H, ∀ x b, M.meanReward h x b ∈ Set.Icc (0 : ℝ) 1)
    (NΔ : Finset (EuclideanSpace ℝ (Fin d)))
    (NV : Finset (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ))
    (hNΔ : ∀ Δ' ∈ NΔ, ‖Δ'‖ ≤ 4 * Real.sqrt d + 1)
    (hcovΔ : ∀ Δ : EuclideanSpace ℝ (Fin d), ‖Δ‖ ≤ 4 * Real.sqrt d →
      ∃ Δ' ∈ NΔ, ‖Δ - Δ'‖ ≤ 1 / T)
    (hcovV : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 2 * Real.sqrt d →
      ∀ Λ : Matrix (Fin d) (Fin d) ℝ, (∀ i j, |Λ i j| ≤ Rc) →
      ∃ p ∈ NV, ∀ x, |vfun ϕ θ Λ x - vfun ϕ p.1 p.2 x| ≤ 1 / (8 * Real.sqrt d * T))
    (hnet : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ∀ Δ' ∈ NΔ, ∀ p ∈ NV,
      ∑ i ∈ Finset.Ico 1 t, noise M H s r a (vfun ϕ p.1 p.2) i h *
          inner ℝ (ϕ (s i h) (a i h)) Δ' ≤
        1 / 4 * ∑ i ∈ Finset.Ico 1 t, (inner ℝ (ϕ (s i h) (a i h)) Δ') ^ 2 + 2 * ℓ)
    (hB : 2 * ℓ + 4 + 2 * Real.sqrt d ≤ B) :
    ConcEvent M ϕ H T s r a Rc B := by
  intro t ht h hh θ hθ Λ hΛ Δ hΔ
  obtain ⟨p, hp, hpV⟩ := hcovV θ hθ Λ hΛ
  obtain ⟨Δ', hΔ', hΔΔ'⟩ := hcovΔ Δ hΔ
  have ht' := Finset.mem_Icc.1 ht
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (ht'.1.trans ht'.2))
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set V := vfun ϕ θ Λ with hVdef
  set V' := vfun ϕ p.1 p.2 with hV'def
  set e : ℝ := (3 + (8 * Real.sqrt d + 1) / 4) / T with he
  have he0 : 0 ≤ e := by positivity
  have key : ∀ i ∈ Finset.Ico 1 t,
      noise M H s r a V i h * inner ℝ (ϕ (s i h) (a i h)) Δ -
          1 / 4 * (inner ℝ (ϕ (s i h) (a i h)) Δ) ^ 2 ≤
        noise M H s r a V' i h * inner ℝ (ϕ (s i h) (a i h)) Δ' -
          1 / 4 * (inner ℝ (ϕ (s i h) (a i h)) Δ') ^ 2 + e := by
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    have hiT : i ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨hi'.1, by omega⟩
    have hVm := CE_vfun_mem ϕ θ Λ
    have hV'm := CE_vfun_mem ϕ p.1 p.2
    have hVb : ∀ x, |V x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hVm x).1], (hVm x).2⟩
    have hV'b : ∀ x, |V' x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hV'm x).1], (hV'm x).2⟩
    have hηd := CE_noise_diff M H s r a V V' i h _ hVb hV'b hpV
    have hη' := CE_noise_abs_le M H s r a V' i h (hr i hiT h hh) (hmr h hh _ _) hV'm
    set x := ϕ (s i h) (a i h)
    have hx := hϕ (s i h) (a i h)
    have hu : |inner ℝ x Δ| ≤ 4 * Real.sqrt d :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg Δ, norm_nonneg x])
    have hu' : |inner ℝ x Δ'| ≤ 4 * Real.sqrt d + 1 :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg Δ', norm_nonneg x, hNΔ Δ' hΔ'])
    have hud : |inner ℝ x Δ - inner ℝ x Δ'| ≤ 1 / T := by
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have : 0 ≤ 1 / (T : ℝ) := by positivity
      nlinarith [norm_nonneg (Δ - Δ'), norm_nonneg x]
    have hus : |inner ℝ x Δ' + inner ℝ x Δ| ≤ 8 * Real.sqrt d + 1 :=
      (abs_add_le _ _).trans (by linarith)
    have hud' : |inner ℝ x Δ' - inner ℝ x Δ| ≤ 1 / T := by rwa [abs_sub_comm]
    have m1 := CE_mul_le_of_abs hηd hu
    have m2 := CE_mul_le_of_abs hη' hud
    have m3 := CE_mul_le_of_abs hud' hus
    have e1 : 2 * (1 / (8 * Real.sqrt d * T)) * (4 * Real.sqrt d) = 1 / T := by
      field_simp; ring
    have e2 : e = 1 / T + 2 * (1 / T) + 1 / 4 * ((1 / T) * (8 * Real.sqrt d + 1)) := by
      rw [he]; field_simp; ring
    have id1 : noise M H s r a V i h * inner ℝ x Δ - noise M H s r a V' i h * inner ℝ x Δ' =
        (noise M H s r a V i h - noise M H s r a V' i h) * inner ℝ x Δ +
        noise M H s r a V' i h * (inner ℝ x Δ - inner ℝ x Δ') := by ring
    have id2 : (inner ℝ x Δ') ^ 2 - (inner ℝ x Δ) ^ 2 =
        (inner ℝ x Δ' - inner ℝ x Δ) * (inner ℝ x Δ' + inner ℝ x Δ) := by ring
    rw [e1] at m1
    rw [e2]
    nlinarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hn := hnet t ht h hh Δ' hΔ' p hp
  have hcnt : ((t - 1 : ℕ) : ℝ) * e ≤ 4 + 2 * Real.sqrt d := by
    have : ((t - 1 : ℕ) : ℝ) ≤ T := by
      have : t - 1 ≤ T := by omega
      exact_mod_cast this
    calc ((t - 1 : ℕ) : ℝ) * e ≤ T * e := mul_le_mul_of_nonneg_right this he0
      _ = 3 + (8 * Real.sqrt d + 1) / 4 := by rw [he]; field_simp
      _ ≤ 4 + 2 * Real.sqrt d := by linarith
  linarith

lemma CE_net_tail {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ : ℝ)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ mΩ) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
    (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A)
    (hM : IsLowRank M H ϕ) (hrun : IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol)
    (t h : ℕ) (ht : t ∈ Finset.Icc 1 T) (hh : h ∈ Finset.Icc 1 H)
    (Δ' : EuclideanSpace ℝ (Fin d)) (V' : S → ℝ) (hV' : ∀ x, V' x ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : ℝ) :
    μ {ω | 1 / 4 * ∑ i ∈ Finset.Ico 1 t,
          (inner ℝ (ϕ (st i h ω) (pol i h (st i h ω) ω)) Δ') ^ 2 + 2 * ℓ <
        ∑ i ∈ Finset.Ico 1 t, noise M H (fun j k => st j k ω) (fun j k => rw j k ω)
          (fun j k => pol j k (st j k ω) ω) V' i h *
          inner ℝ (ϕ (st i h ω) (pol i h (st i h ω) ω)) Δ'} ≤
      ENNReal.ofReal (Real.exp (-ℓ)) := by
  have ht' := Finset.mem_Icc.1 ht
  have hh' := Finset.mem_Icc.1 hh
  have hV'b : ∀ x, |V' x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hV' x).1], (hV' x).2⟩
  set G : ℕ → MeasurableSpace Ω := fun n => 𝓕 (timeIdx H (1 + n) h) with hGdef
  have hti : ∀ n, timeIdx H (1 + n) h = n * (H + 1) + h := by
    intro n; unfold timeIdx; rw [Nat.add_sub_cancel_left]
  have hmono : Monotone G := by
    intro n n' hnn'
    apply 𝓕.mono
    rw [hti, hti]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hnn') _
  have hmem : ∀ n, n < t - 1 → 1 + n ∈ Finset.Icc 1 T := fun n hn =>
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hGle : ∀ n, G n ≤ G (n + 1) := fun n => hmono (Nat.le_succ n)
  set xs : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n ω => ϕ (st (1 + n) h ω) (pol (1 + n) h (st (1 + n) h ω) ω) with hxs
  set PV : ℕ → Ω → ℝ := fun n ω =>
    ∑' y, (M.P h (st (1 + n) h ω) (pol (1 + n) h (st (1 + n) h ω) ω) y).toReal * V' y with hPV
  set mr : ℕ → Ω → ℝ := fun n ω =>
    M.meanReward h (st (1 + n) h ω) (pol (1 + n) h (st (1 + n) h ω) ω) with hmr
  set b : ℕ → Ω → ℝ := fun n ω => inner ℝ (xs n ω) Δ' with hb
  set m : ℕ → Ω → ℝ := fun n ω => -(mr n ω + if h < H then PV n ω else 0) with hm
  set η : ℕ → Ω → ℝ := fun n ω => noise M H (fun j k => st j k ω) (fun j k => rw j k ω)
      (fun j k => pol j k (st j k ω) ω) V' (1 + n) h with hη
  have hRF := fun n (hn : n < t - 1) =>
    run_reward_facts M ϕ R ρ μ 𝓕 st rw θhat pol hM hrun (1 + n) h (hmem n hn) hh
  have hTF := fun n (hn : n < t - 1) (hlt : h < H) =>
    run_trans_facts M ϕ R ρ μ 𝓕 st rw θhat pol hM hrun (1 + n) h (hmem n hn)
      (Finset.mem_Ico.2 ⟨hh'.1, hlt⟩) (fun x _ => V' x) (fun x => measurable_const)
      (fun x _ => hV'b x)
  have hxm : ∀ n < t - 1, Measurable[G n] (xs n) := fun n hn => (hRF n hn).2.2.1
  have hmrm : ∀ n < t - 1, Measurable[G n] (mr n) := fun n hn => (hRF n hn).2.2.2.1
  have hPVm : ∀ n < t - 1, h < H → Measurable[G n] (PV n) := fun n hn hlt =>
    (hTF n hn hlt).1
  have hmr01 : ∀ n < t - 1, ∀ ω, mr n ω ∈ Set.Icc (0 : ℝ) 1 := fun n hn ω =>
    (hRF n hn).2.1 _ _
  have hPV01 : ∀ n ω, PV n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ω => CE_pmf_tsum_mem _ _ hV'
  have hbm : ∀ n < t - 1, Measurable[G n] (b n) := fun n hn =>
    (hxm n hn).inner measurable_const
  have hbB : ∀ n < t - 1, ∀ ω, |b n ω| ≤ ‖Δ'‖ + 2 := by
    intro n hn ω
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := hM.feature_norm (st (1 + n) h ω) (pol (1 + n) h (st (1 + n) h ω) ω)
    nlinarith [norm_nonneg Δ', norm_nonneg (xs n ω)]
  have hmm : ∀ n < t - 1, Measurable[G n] (m n) := by
    intro n hn
    by_cases hlt : h < H
    · simp only [hm, hlt, if_true]
      exact ((hmrm n hn).add (hPVm n hn hlt)).neg
    · simp only [hm, hlt, if_false]
      exact ((hmrm n hn).add measurable_const).neg
  have hmB : ∀ n < t - 1, ∀ ω, |m n ω| ≤ ‖Δ'‖ + 2 := by
    intro n hn ω
    have h1 := hmr01 n hn ω
    have h2 := hPV01 n ω
    have hn0 := norm_nonneg Δ'
    simp only [hm]
    split_ifs
    · rw [abs_neg, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [abs_neg, abs_le]; constructor <;> linarith [h1.1, h1.2]
  have hrwm : ∀ n < t - 1, Measurable[G (n + 1)] (rw (1 + n) h) := by
    intro n hn
    refine (hrun.reward_meas (1 + n) (hmem n hn) h hh).mono (𝓕.mono ?_) le_rfl
    show timeIdx H (1 + n) h + 1 ≤ timeIdx H (1 + (n + 1)) h
    rw [hti, hti]; nlinarith
  have hηeq : ∀ n ω, η n ω = (rw (1 + n) h ω - mr n ω) +
      (if h < H then V' (st (1 + n) (h + 1) ω) - PV n ω else 0) := by
    intro n ω; simp only [hη, noise, hmr, hPV]
  have hηm : ∀ n < t - 1, Measurable[G (n + 1)] (η n) := by
    intro n hn
    have e : η n = fun ω => (rw (1 + n) h ω - mr n ω) +
        (if h < H then V' (st (1 + n) (h + 1) ω) - PV n ω else 0) := funext (hηeq n)
    rw [e]
    refine ((hrwm n hn).sub ((hmrm n hn).mono (hGle n) le_rfl)).add ?_
    by_cases hlt : h < H
    · simp only [hlt, if_true]
      refine Measurable.sub ?_ ((hPVm n hn hlt).mono (hGle n) le_rfl)
      refine (hTF n hn hlt).2.1.mono (𝓕.mono ?_) le_rfl
      show timeIdx H (1 + n) (h + 1) ≤ timeIdx H (1 + (n + 1)) h
      unfold timeIdx; rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; nlinarith
    · simp only [hlt, if_false]; exact measurable_const
  have hrange : ∀ n < t - 1, ∀ᵐ ω ∂μ, m n ω ≤ η n ω ∧ η n ω ≤ m n ω + 2 := by
    intro n hn
    filter_upwards [(hRF n hn).1] with ω hω
    rw [hηeq]
    have h1 := hV' (st (1 + n) (h + 1) ω)
    simp only [hm]
    split_ifs <;> constructor <;> linarith [hω.1, hω.2, h1.1, h1.2]
  have hmean : ∀ n < t - 1, ∀ Y : Ω → ℝ, Measurable[G n] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * η n ω ∂μ = 0 := by
    intro n hn Y hY ⟨C0, hC00⟩
    have hYm : Measurable Y := hY.mono (𝓕.le _) le_rfl
    set C := max C0 0 with hCdef
    have hC0 : 0 ≤ C := le_max_right _ _
    have hC : ∀ ω, |Y ω| ≤ C := fun ω => (hC00 ω).trans (le_max_left _ _)
    have hrwM : Measurable (rw (1 + n) h) := (hrwm n hn).mono (𝓕.le _) le_rfl
    have hmrM : Measurable (mr n) := (hmrm n hn).mono (𝓕.le _) le_rfl
    have hI1 : Integrable (fun ω => Y ω * (rw (1 + n) h ω - mr n ω)) μ := by
      refine (integrable_const (C * 2)).mono'
        ((hYm.mul (hrwM.sub hmrM)).aestronglyMeasurable) ?_
      filter_upwards [(hRF n hn).1] with ω hω
      have h1 := hmr01 n hn ω
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC ω) (abs_le.2 ⟨by linarith [hω.1, hω.2, h1.1, h1.2],
        by linarith [hω.1, hω.2, h1.1, h1.2]⟩) (abs_nonneg _) hC0
    have hR1 : ∫ ω, Y ω * (rw (1 + n) h ω - mr n ω) ∂μ = 0 := (hRF n hn).2.2.2.2 Y hY ⟨C0, hC00⟩
    have e : (fun ω => Y ω * η n ω) = fun ω => Y ω * (rw (1 + n) h ω - mr n ω) +
        Y ω * (if h < H then V' (st (1 + n) (h + 1) ω) - PV n ω else 0) := by
      funext ω; rw [hηeq]; ring
    rw [e]
    by_cases hlt : h < H
    · simp only [hlt, if_true]
      have hTm := (hTF n hn hlt).2.1.mono (𝓕.le _) le_rfl
      have hPVM : Measurable (PV n) := (hPVm n hn hlt).mono (𝓕.le _) le_rfl
      have hI2 : Integrable (fun ω => Y ω * (V' (st (1 + n) (h + 1) ω) - PV n ω)) μ := by
        refine (integrable_const (C * 2)).mono'
          ((hYm.mul (hTm.sub hPVM)).aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
        intro ω
        have h1 := hV' (st (1 + n) (h + 1) ω)
        have h2 := hPV01 n ω
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hC ω) (abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2],
          by linarith [h1.1, h1.2, h2.1, h2.2]⟩) (abs_nonneg _) hC0
      rw [integral_add hI1 hI2, hR1, zero_add]
      exact (hTF n hn hlt).2.2 Y hY ⟨C0, hC00⟩
    · simp only [hlt, if_false, mul_zero, add_zero]
      exact hR1
  have key := supermart_tail μ G (fun n => 𝓕.le _) hmono (t - 1) η b m (‖Δ'‖ + 2)
    hbm hbB hmm hmB hηm hrange hmean (1 / 2) ℓ (by norm_num)
  refine le_trans (measure_mono ?_) key
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range] at hω
  calc 1 / 2 / 2 * ∑ n ∈ Finset.range (t - 1), b n ω ^ 2 + ℓ / (1 / 2)
      = 1 / 4 * ∑ n ∈ Finset.range (t - 1), b n ω ^ 2 + 2 * ℓ := by ring
    _ < _ := hω
    _ = _ := Finset.sum_congr rfl (fun k _ => mul_comm _ _)

lemma CE_arith (K₀ c L X a2 : ℝ) (d T : ℕ) (hK₀ : 0 < K₀) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hdT : d ≤ T) (hL2 : Real.log 2 ≤ L) (hLT : Real.log T ≤ L) (ha2 : a2 ≤ 2 * L)
    (hX : X ≤ K₀ * (d : ℝ) ^ 2 * (Real.log (1 + c * (d : ℝ) ^ 2 * L) +
      Real.log (2 + (d : ℝ) * T))) :
    2 * (a2 + X) + 4 + 2 * Real.sqrt d ≤
      (20 * K₀ + 20) * (1 + Real.log (1 + c)) * (d : ℝ) ^ 2 * L := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdTR : (d : ℝ) ≤ T := by exact_mod_cast hdT
  have hTR : (1 : ℝ) ≤ T := le_trans hdR hdTR
  have hlog2 := Real.log_two_gt_d9
  have hL0 : 0 < L := by linarith
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := le_self_pow₀ hdR (by norm_num)
  set D : ℝ := (d : ℝ) ^ 2 with hD
  have hD1 : 1 ≤ D := le_trans hdR hdd
  have hc0 : 0 ≤ c := by linarith
  set lc := Real.log (1 + c) with hlc
  have hlc0 : 0 ≤ lc := Real.log_nonneg (by linarith)
  have l1 : Real.log (1 + c * D * L) ≤ lc + Real.log (1 + D) + Real.log (1 + L) := by
    rw [hlc, ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have e : (1 + c) * (1 + D) * (1 + L) =
        1 + c * D * L + (c + D + L + c * D + c * L + D * L) := by ring
    have : 0 ≤ c + D + L + c * D + c * L + D * L := by positivity
    linarith
  have hT2 : Real.log ((T : ℝ) ^ 2) = 2 * Real.log T := by
    rw [Real.log_pow]; push_cast; ring
  have hDT : D ≤ (T : ℝ) ^ 2 := by rw [hD]; exact pow_le_pow_left₀ (by positivity) hdTR 2
  have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ hTR
  have l2 : Real.log (1 + D) ≤ 3 * L := by
    have : Real.log (1 + D) ≤ Real.log (2 * (T : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), hT2] at this
    linarith
  have l3 : Real.log (1 + L) ≤ L := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + L by linarith); linarith
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    have : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hdT2 : (d : ℝ) * T ≤ (T : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hdTR (by positivity)
  have l4 : Real.log (2 + (d : ℝ) * T) ≤ 4 * L := by
    have : Real.log (2 + (d : ℝ) * T) ≤ Real.log (3 * (T : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), hT2] at this
    linarith
  have l5 : lc ≤ 8 * L * lc := by
    have h := mul_nonneg hlc0 (show 0 ≤ 8 * L - 1 by linarith)
    have e : lc * (8 * L - 1) = 8 * L * lc - lc := by ring
    linarith
  have hsum : Real.log (1 + c * D * L) + Real.log (2 + (d : ℝ) * T) ≤ 8 * ((1 + lc) * L) := by
    have e : 8 * ((1 + lc) * L) = 8 * L + 8 * L * lc := by ring
    linarith
  set P := (1 + lc) * D * L with hPdef
  have hP : 0 ≤ P := by positivity
  have hXb : X ≤ 8 * K₀ * P := by
    have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ K₀ * D by positivity)
    have e : K₀ * D * (8 * ((1 + lc) * L)) = 8 * K₀ * P := by rw [hPdef]; ring
    linarith
  have hq : 1 ≤ (1 + lc) * D := one_le_mul_of_one_le_of_one_le (by linarith) hD1
  have hLP : L ≤ P := by
    have := mul_le_mul_of_nonneg_right hq hL0.le
    rw [hPdef]; linarith
  have hDLP : D * L ≤ P := by
    have : 0 ≤ lc * D * L := by positivity
    have e : P = D * L + lc * D * L := by rw [hPdef]; ring
    linarith
  have h2 : 2 * a2 ≤ 4 * P := by linarith
  have hsq : Real.sqrt d ≤ D := by
    calc Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt hdd
      _ = d := Real.sqrt_sq (by positivity)
      _ ≤ D := hdd
  have h6 : 6 * D ≤ 9 * (D * L) := by
    have h := mul_nonneg (by linarith : (0 : ℝ) ≤ D) (show 0 ≤ 9 * L - 6 by linarith)
    have e : D * (9 * L - 6) = 9 * (D * L) - 6 * D := by ring
    linarith
  have h3 : 4 + 2 * Real.sqrt d ≤ 9 * P := by linarith
  have hKP : 0 ≤ K₀ * P := mul_nonneg hK₀.le hP
  have e : (20 * K₀ + 20) * (1 + lc) * D * L = 20 * (K₀ * P) + 20 * P := by
    rw [hPdef]; ring
  rw [e]
  have e2 : 8 * K₀ * P = 8 * (K₀ * P) := by ring
  linarith

theorem solution : ∃ K : ℝ, 0 < K ∧
    ∀ {S : Type u} {A : Type v} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
      (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ δ c : ℝ)
      {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
      (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A),
      IsLowRank M H ϕ → 2 ≤ H * T → 0 < δ → δ < 1 → 1 ≤ c →
      IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol →
      μ {ω | ¬ ConcEvent M ϕ H T (fun j k => st j k ω) (fun j k => rw j k ω)
          (fun j k => pol j k (st j k ω) ω) (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ))
          (K * (1 + Real.log (1 + c)) * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ))}
        ≤ ENNReal.ofReal (δ / 2) := by
  obtain ⟨K₀, hK₀, hcov⟩ := cover_nets.{u, v}
  refine ⟨20 * K₀ + 20, by linarith, ?_⟩
  intro S A _ d H T M ϕ R ρ δ c Ω _ μ _ 𝓕 st rw θhat pol hM hHT hδ hδ1 hc hrun
  set L := Real.log ((H : ℝ) * T / δ) with hLdef
  have hH : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · simp [h0] at hHT
    · exact h0
  have hT : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0] at hHT
    · exact h0
  have hHTR : (2 : ℝ) ≤ (H : ℝ) * T := by exact_mod_cast hHT
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hLsplit : L = Real.log ((H : ℝ) * T) + Real.log (1 / δ) := by
    rw [hLdef, div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hlogHT2 : Real.log 2 ≤ Real.log ((H : ℝ) * T) := Real.log_le_log (by norm_num) hHTR
  have hL2 : Real.log 2 ≤ L := by linarith
  have hlog2 := Real.log_two_gt_d9
  have hL0 : 0 < L := by linarith
  have hLT : Real.log T ≤ L := by
    have : Real.log T ≤ Real.log ((H : ℝ) * T) :=
      Real.log_le_log (by positivity) (by nlinarith)
    linarith
  have ha2 : Real.log (2 / δ) + Real.log ((H : ℝ) * T) ≤ 2 * L := by
    have : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
      rw [div_eq_mul_one_div, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hgood : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
      rw t h ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Filter.eventually_all_finset]; intro t ht
    rw [Filter.eventually_all_finset]; intro h hh
    exact (run_reward_facts M ϕ R ρ μ 𝓕 st rw θhat pol hM hrun t h ht hh).1
  have hnull : μ {ω | ¬ ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
      rw t h ω ∈ Set.Icc (0 : ℝ) 1} = 0 := ae_iff.1 hgood
  have hmr : ∀ h ∈ Finset.Icc 1 H, ∀ x b, M.meanReward h x b ∈ Set.Icc (0 : ℝ) 1 :=
    fun h hh => (run_reward_facts M ϕ R ρ μ 𝓕 st rw θhat pol hM hrun 1 h
      (Finset.mem_Icc.2 ⟨le_rfl, hT⟩) hh).2.1
  have hlc0 : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    intro ω hω
    apply hω
    intro t ht h hh θ _ Λ _ Δ _
    have hΔ0 : Δ = 0 := Subsingleton.elim _ _
    subst hΔ0
    simp
  by_cases hTd : T < d
  ·
    refine le_trans (measure_mono ?_) (le_of_eq hnull |>.trans (zero_le'))
    intro ω hω hg
    apply hω
    intro t ht h hh θ hθ Λ hΛ Δ hΔ
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
    have hsd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    have hterm : ∀ i ∈ Finset.Ico 1 t,
        noise M H (fun j k => st j k ω) (fun j k => rw j k ω)
          (fun j k => pol j k (st j k ω) ω) (vfun ϕ θ Λ) i h *
          inner ℝ (ϕ (st i h ω) (pol i h (st i h ω) ω)) Δ ≤ 2 * (4 * Real.sqrt d) := by
      intro i hi
      have hi' := Finset.mem_Ico.1 hi
      have ht' := Finset.mem_Icc.1 ht
      have hiT : i ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨hi'.1, by omega⟩
      apply CE_mul_le_of_abs
      · exact CE_noise_abs_le M H _ _ _ _ i h (hg i hiT h hh) (hmr h hh _ _)
          (CE_vfun_mem ϕ θ Λ)
      · refine (abs_real_inner_le_norm _ _).trans ?_
        have := hM.feature_norm (st i h ω) (pol i h (st i h ω) ω)
        nlinarith [norm_nonneg Δ, norm_nonneg (ϕ (st i h ω) (pol i h (st i h ω) ω))]
    have hs1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hs1
    have hcnt : ((t - 1 : ℕ) : ℝ) ≤ d := by
      have ht' := Finset.mem_Icc.1 ht
      have : t - 1 ≤ d := by omega
      exact_mod_cast this
    have hsq : Real.sqrt d ≤ d := by
      calc Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = d := Real.sqrt_sq (by positivity)
    have hsq2 : 0 ≤ ∑ i ∈ Finset.Ico 1 t,
        (inner ℝ (ϕ (st i h ω) (pol i h (st i h ω) ω)) Δ) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hB : 8 * (d : ℝ) ^ 2 ≤ (20 * K₀ + 20) * (1 + Real.log (1 + c)) * (d : ℝ) ^ 2 * L := by
      have h1 : (20 : ℝ) ≤ (20 * K₀ + 20) * (1 + Real.log (1 + c)) := by nlinarith
      have h2 : 0 ≤ (d : ℝ) ^ 2 := by positivity
      have h3 : (20 : ℝ) * (d : ℝ) ^ 2 * L ≤
          (20 * K₀ + 20) * (1 + Real.log (1 + c)) * (d : ℝ) ^ 2 * L := by
        have := mul_le_mul_of_nonneg_right h1 (mul_nonneg h2 hL0.le)
        nlinarith
      nlinarith
    have : ((t - 1 : ℕ) : ℝ) * (2 * (4 * Real.sqrt d)) ≤ 8 * (d : ℝ) ^ 2 := by
      have := mul_le_mul hcnt hsq hsd0 (by positivity)
      nlinarith
    linarith

  have hdT : d ≤ T := not_lt.1 hTd
  obtain ⟨NΔ, NV, hNΔ, hcovΔ, hcovV, hcard⟩ :=
    hcov ϕ hM.feature_norm T hdpos hT (c * (d : ℝ) ^ 2 * L) (by positivity)
  have hNΔne : NΔ.Nonempty := by
    obtain ⟨Δ', h, -⟩ := hcovΔ 0 (by simp)
    exact ⟨Δ', h⟩
  have hNVne : NV.Nonempty := by
    obtain ⟨p, h, -⟩ := hcovV 0 (by simp) 0 (fun i j => by simp; positivity)
    exact ⟨p, h⟩
  have hnΔ : (1 : ℝ) ≤ NΔ.card := by exact_mod_cast hNΔne.card_pos
  have hnV : (1 : ℝ) ≤ NV.card := by exact_mod_cast hNVne.card_pos
  set ℓ := Real.log (2 / δ) + Real.log ((H : ℝ) * T) +
    (Real.log NΔ.card + Real.log NV.card) with hℓ
  have hexp : Real.exp (-ℓ) * ((T * H * NΔ.card * NV.card : ℕ) : ℝ) = δ / 2 := by
    rw [Real.exp_neg, hℓ, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (by positivity), Real.exp_log (by positivity),
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
    push_cast
    field_simp
  have hB := CE_arith K₀ c L (Real.log NΔ.card + Real.log NV.card)
    (Real.log (2 / δ) + Real.log ((H : ℝ) * T)) d T hK₀ hc hdpos hdT hL2 hLT ha2 hcard
  set I := (Finset.Icc 1 T ×ˢ Finset.Icc 1 H) ×ˢ (NΔ ×ˢ NV) with hI
  set Bad : (ℕ × ℕ) × (EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) ×
      Matrix (Fin d) (Fin d) ℝ)) → Set Ω := fun q => {ω | 1 / 4 * ∑ i ∈ Finset.Ico 1 q.1.1,
          (inner ℝ (ϕ (st i q.1.2 ω) (pol i q.1.2 (st i q.1.2 ω) ω)) q.2.1) ^ 2 + 2 * ℓ <
        ∑ i ∈ Finset.Ico 1 q.1.1, noise M H (fun j k => st j k ω) (fun j k => rw j k ω)
          (fun j k => pol j k (st j k ω) ω) (vfun ϕ q.2.2.1 q.2.2.2) i q.1.2 *
          inner ℝ (ϕ (st i q.1.2 ω) (pol i q.1.2 (st i q.1.2 ω) ω)) q.2.1} with hBad
  have hsub : {ω | ¬ ConcEvent M ϕ H T (fun j k => st j k ω) (fun j k => rw j k ω)
          (fun j k => pol j k (st j k ω) ω) (c * (d : ℝ) ^ 2 * L)
          ((20 * K₀ + 20) * (1 + Real.log (1 + c)) * (d : ℝ) ^ 2 * L)} ⊆
      {ω | ¬ ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, rw t h ω ∈ Set.Icc (0 : ℝ) 1} ∪
        ⋃ q ∈ I, Bad q := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_setOf_eq,
      not_not] at hcon
    obtain ⟨hg, hn⟩ := hcon
    apply hω
    refine CE_det M ϕ hdpos hM.feature_norm _ _ _ _ _ ℓ hg hmr NΔ NV hNΔ hcovΔ hcovV ?_ hB
    intro t ht h hh Δ' hΔ' p hp
    have := hn ((t, h), (Δ', p)) (Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨ht, hh⟩,
      Finset.mem_product.2 ⟨hΔ', hp⟩⟩)
    exact not_lt.1 this
  have hBadμ : ∀ q ∈ I, μ (Bad q) ≤ ENNReal.ofReal (Real.exp (-ℓ)) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
    obtain ⟨ht, hh⟩ := Finset.mem_product.1 hq1
    exact CE_net_tail M ϕ R ρ μ 𝓕 st rw θhat pol hM hrun q.1.1 q.1.2 ht hh q.2.1
      (vfun ϕ q.2.2.1 q.2.2.2) (CE_vfun_mem ϕ _ _) ℓ
  have hIcard : I.card = T * H * NΔ.card * NV.card := by
    rw [hI, Finset.card_product, Finset.card_product, Finset.card_product, Nat.card_Icc,
      Nat.card_Icc]
    simp only [Nat.add_sub_cancel]; ring
  calc _ ≤ μ ({ω | ¬ ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
          rw t h ω ∈ Set.Icc (0 : ℝ) 1} ∪ ⋃ q ∈ I, Bad q) := measure_mono hsub
    _ ≤ μ {ω | ¬ ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
          rw t h ω ∈ Set.Icc (0 : ℝ) 1} + μ (⋃ q ∈ I, Bad q) := measure_union_le _ _
    _ ≤ 0 + ∑ q ∈ I, μ (Bad q) := by rw [hnull]; gcongr; exact measure_biUnion_finset_le _ _
    _ ≤ 0 + ∑ q ∈ I, ENNReal.ofReal (Real.exp (-ℓ)) := by gcongr with q hq; exact hBadμ q hq
    _ = ENNReal.ofReal (δ / 2) := by
      rw [zero_add, Finset.sum_const, nsmul_eq_mul, hIcard, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm, hexp]
