-- Prove2me | solution 2 for LiqProvision.Oligopoly.theorem_3_11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T06:49:49.496225+00:00
-- url     : https://prove2.me/submissions/5a7d7211-e45d-4e6e-9483-e91bcc9e4048
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8b.hex_27.Def_LiqProvision_Oligopoly_Model
import Theorems.hex_f0.hex_ed.Thm_LiqProvision_Oligopoly_lemma_3_6
import Theorems.hex_49.hex_ec.Thm_LiqProvision_Oligopoly_theorem_3_8
import Theorems.hex_e3.hex_7c.Thm_LiqProvision_Oligopoly_theorem_3_11_existence

open Filter MeasureTheory Set intervalIntegral
open scoped Topology ContDiff

namespace LiqProvThm311

open LiqProvision.Oligopoly

private lemma diffAt_of_ps {P : ℝ → ℝ} (hP : IsPriceSchedule P) {n : ℝ} (hn : n ≠ 0) :
    DifferentiableAt ℝ P n :=
  (hP.2.2.differentiableOn (by decide)).differentiableAt (isOpen_compl_singleton.mem_nhds hn)

private lemma contDiffOn_deriv_of_ps {P : ℝ → ℝ} (hP : IsPriceSchedule P) :
    ContDiffOn ℝ 1 (deriv P) {0}ᶜ :=
  hP.2.2.deriv_of_isOpen isOpen_compl_singleton (m := 1) (by decide)

private lemma continuousOn_deriv_of_ps {P : ℝ → ℝ} (hP : IsPriceSchedule P) :
    ContinuousOn (deriv P) {0}ᶜ :=
  (contDiffOn_deriv_of_ps hP).continuousOn

private noncomputable def scalarObj (M : Params) (P : ℝ → ℝ) (y n : ℝ) : ℝ :=
  y * n - P n - ((M.K : ℝ) * M.γc / 2) * n ^ 2

private lemma clientObj_const (M : Params) (P : ℝ → ℝ) (y n : ℝ) :
    clientObj M (fun _ => P) y (fun _ => n) = (M.K : ℝ) * scalarObj M P y n := by
  simp only [clientObj, scalarObj, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private noncomputable def optTradeSym (M : Params) (P : ℝ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℝ, IsClientMax M (fun _ => P) y (fun _ => n) then h.choose else 0

private lemma isClientMax_optTradeSym {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) (y : ℝ) :
    IsClientMax M (fun _ => P) y (fun _ => optTradeSym M P y) := by
  classical
  obtain ⟨v, hv_max, hv_uniq⟩ := hP.2 y
  have hsym : ∀ i j : Fin M.K, v i = v j := fun i j => by
    let σ := Equiv.swap i j
    have hvσ : IsClientMax M (fun _ => P) y (v ∘ σ) := fun u => by
      have heq : clientObj M (fun _ => P) y (v ∘ σ) = clientObj M (fun _ => P) y v := by
        simp only [clientObj, Function.comp_apply]
        rw [Equiv.sum_comp σ v, Equiv.sum_comp σ (fun k => P (v k))]
      rw [heq]; exact hv_max u
    have hveq : v ∘ σ = v := hv_uniq (v ∘ σ) hvσ
    simpa [σ] using congrFun hveq j
  let k₀ : Fin M.K := ⟨0, hK⟩
  have hex : ∃ n : ℝ, IsClientMax M (fun _ => P) y (fun _ => n) := by
    refine ⟨v k₀, ?_⟩
    have hconst : (fun _ : Fin M.K => v k₀) = v := funext fun j => hsym k₀ j
    simpa only [hconst] using hv_max
  unfold optTradeSym
  rw [dif_pos hex]
  exact hex.choose_spec

private lemma optTradeSym_eq_of_isClientMax {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) {y : ℝ} {v : Fin M.K → ℝ}
    (hv : IsClientMax M (fun _ => P) y v) (k : Fin M.K) :
    v k = optTradeSym M P y := by
  obtain ⟨_, _, huniq⟩ := hP.2 y
  have hmax := isClientMax_optTradeSym hK hP y
  have heq : v = fun _ => optTradeSym M P y := (huniq v hv).trans (huniq _ hmax).symm
  exact congrFun heq k

private lemma optTradeSym_isMax_scalar {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) (y n : ℝ) :
    scalarObj M P y n ≤ scalarObj M P y (optTradeSym M P y) := by
  have hmax := isClientMax_optTradeSym hK hP y (fun _ => n)
  rw [clientObj_const, clientObj_const] at hmax
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hK)).mp hmax

private lemma optTradeSym_unique_scalar {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) {y n : ℝ}
    (hn : ∀ m, scalarObj M P y m ≤ scalarObj M P y n) :
    n = optTradeSym M P y := by
  by_contra hne
  have hKpos : (0 : ℝ) < M.K := Nat.cast_pos.mpr hK
  have hn_sym : IsClientMax M (fun _ => P) y (fun _ => n) := fun v => by
    refine (isClientMax_optTradeSym hK hP y v).trans ?_
    rw [clientObj_const, clientObj_const]
    exact mul_le_mul_of_nonneg_left (hn (optTradeSym M P y)) hKpos.le
  exact hne (optTradeSym_eq_of_isClientMax hK hP hn_sym ⟨0, hK⟩)

private lemma continuous_optTradeSym {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) : Continuous (optTradeSym M P) := by
  refine continuous_iff_seqContinuous.mpr fun y y₀ hy => ?_
  let n := optTradeSym M P; let n₀ := n y₀; let H := scalarObj M P
  let cP (z : ℝ) := 2 * (H z (n z) - H y₀ n₀ + |n₀| / 2)
  have hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2) := by
    simp only [H, scalarObj]
    exact ((continuous_fst.mul continuous_snd).sub (hP.1.1.comp continuous_snd)).sub
      (continuous_const.mul (continuous_snd.pow 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((by simpa [sub_self] using ((tendsto_const_nhds
    (x := y₀)).sub hy).abs : Tendsto (fun i => |y₀ - y i|) atTop (𝓝 0)).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let B := max 0 (max (cP (y₀ + 1)) (cP (y₀ - 1)))
  have hbdd : ∀ i ≥ N, n (y i) ∈ Icc (-B) B := fun i hiN => by
    have hxy := abs_le.mp (hN i hiN)
    have hstep (z : ℝ) : (z - y i) * n (y i) ≤ cP z / 2 := by
      have h1 := optTradeSym_isMax_scalar hK hP (y i) n₀
      have h2 := optTradeSym_isMax_scalar hK hP z (n (y i))
      simp only [scalarObj] at h1 h2
      simp only [cP, H, n, scalarObj]; nlinarith [le_abs_self n₀, neg_le_abs n₀]
    exact ⟨by by_contra! hlt; nlinarith [hstep (y₀ - 1), (le_max_left _ _ : 0 ≤ B),
        (le_max_right (cP (y₀ + 1)) _).trans (le_max_right 0 _ : _ ≤ B)],
      by by_contra! hlt; nlinarith [hstep (y₀ + 1), (le_max_left _ _ : 0 ≤ B),
        (le_max_left (cP (y₀ + 1)) _).trans (le_max_right 0 _ : _ ≤ B)]⟩
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hφ (eventually_ge_atTop N))
  obtain ⟨nbar, _, ψ, hψ, hnbar⟩ := isCompact_Icc.tendsto_subseq fun k =>
    hbdd (φ (k + K₀)) (hK₀ _ (Nat.le_add_left _ _))
  have hv := hy.comp (hφ.comp (tendsto_atTop_mono (fun _ => Nat.le_add_right _ K₀) hψ.tendsto_atTop))
  have heq : nbar = n₀ := optTradeSym_unique_scalar hK hP fun m => le_of_tendsto_of_tendsto
    ((hH.continuousAt (x := (y₀, m))).tendsto.comp (hv.prodMk_nhds tendsto_const_nhds))
    ((hH.continuousAt (x := (y₀, nbar))).tendsto.comp (hv.prodMk_nhds hnbar))
    (Eventually.of_forall fun _ => optTradeSym_isMax_scalar hK hP _ m)
  exact ⟨fun k => ψ k + K₀, show Tendsto _ atTop (𝓝 n₀) from heq ▸ hnbar⟩

private lemma optTradeSym_foc {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) {y : ℝ} (hy : optTradeSym M P y ≠ 0) :
    (M.K : ℝ) * M.γc * optTradeSym M P y + deriv P (optTradeSym M P y) = y := by
  let x₀ := optTradeSym M P y
  have hq : HasDerivAt (fun n : ℝ => ((M.K : ℝ) * M.γc / 2) * n ^ 2) ((M.K : ℝ) * M.γc * x₀) x₀ := by
    have h1 := ((hasDerivAt_pow 2 x₀).const_mul ((M.K : ℝ) * M.γc / 2))
    exact h1.congr_deriv (by ring)
  have h := (((hasDerivAt_id' x₀).const_mul y).sub (diffAt_of_ps hP.1 hy).hasDerivAt).sub hq
  have hmax : IsLocalMax (scalarObj M P y) x₀ :=
    Filter.Eventually.of_forall fun n => optTradeSym_isMax_scalar hK hP y n
  have h0 := hmax.hasDerivAt_eq_zero h
  linarith

private lemma monotone_optTradeSym {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) : Monotone (optTradeSym M P) := fun y₁ y₂ hy => by
  rcases eq_or_lt_of_le hy with rfl | hlt; · exact le_rfl
  have h1 := optTradeSym_isMax_scalar hK hP y₁ (optTradeSym M P y₂)
  have h2 := optTradeSym_isMax_scalar hK hP y₂ (optTradeSym M P y₁)
  simp only [scalarObj] at h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr hlt))

private lemma exists_trade_thresholds {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) :
    ∃ aP bP : ℝ, aP ≤ bP ∧
      (∀ y < aP, optTradeSym M P y < 0) ∧
      (∀ y ∈ Icc aP bP, optTradeSym M P y = 0) ∧
      (∀ y > bP, 0 < optTradeSym M P y) := by
  let H0 := -P (optTradeSym M P 0) - (M.K : ℝ) * M.γc / 2 * optTradeSym M P 0 ^ 2
  let yL := min (-1 : ℝ) (-(P (-1) + (M.K : ℝ) * M.γc / 2 + H0 + 1))
  let yR := max (1 : ℝ) (P 1 + (M.K : ℝ) * M.γc / 2 + H0 + 1)
  have hyL : yL < 0 := (min_le_left _ _).trans_lt (by norm_num)
  have hyR : 0 < yR := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hH0 : H0 = -P (optTradeSym M P 0) - (M.K : ℝ) * M.γc / 2 * optTradeSym M P 0 ^ 2 := rfl
  have hnL : optTradeSym M P yL < 0 := lt_of_not_ge fun hge => by
    have h1 := optTradeSym_isMax_scalar hK hP yL (-1)
    have h3 := optTradeSym_isMax_scalar hK hP 0 (optTradeSym M P yL)
    simp only [scalarObj, zero_mul, zero_sub] at h1 h3
    linarith [hH0, min_le_right (-1 : ℝ) (-(P (-1) + (M.K : ℝ) * M.γc / 2 + H0 + 1)),
      mul_nonpos_of_nonpos_of_nonneg hyL.le hge]
  have hnR : 0 < optTradeSym M P yR := lt_of_not_ge fun hle => by
    have h1 := optTradeSym_isMax_scalar hK hP yR 1
    have h3 := optTradeSym_isMax_scalar hK hP 0 (optTradeSym M P yR)
    simp only [scalarObj, zero_mul, zero_sub] at h1 h3
    linarith [hH0, le_max_right (1 : ℝ) (P 1 + (M.K : ℝ) * M.γc / 2 + H0 + 1),
      mul_nonpos_of_nonneg_of_nonpos hyR.le hle]
  let S₀ : Set ℝ := {y : ℝ | optTradeSym M P y = 0}
  obtain ⟨y₀, _, hy₀⟩ := intermediate_value_Icc (hyL.le.trans hyR.le)
    (continuous_optTradeSym hK hP).continuousOn ⟨hnL.le, hnR.le⟩
  have hmono := monotone_optTradeSym hK hP
  have hB : BddBelow S₀ := ⟨yL, fun _ (hy : optTradeSym M P _ = 0) =>
    not_lt.mp fun h => (hmono h.le).not_gt (hy ▸ hnL)⟩
  have hA : BddAbove S₀ := ⟨yR, fun _ (hy : optTradeSym M P _ = 0) =>
    not_lt.mp fun h => (hmono h.le).not_gt (hy ▸ hnR)⟩
  have hcl : IsClosed S₀ := isClosed_singleton.preimage (continuous_optTradeSym hK hP)
  let aP := sInf S₀; let bP := sSup S₀
  have haP := hcl.csInf_mem ⟨y₀, hy₀⟩ hB; have hbP := hcl.csSup_mem ⟨y₀, hy₀⟩ hA
  have hS₀ : S₀ = Icc aP bP := Set.ext fun y => ⟨fun hy => ⟨csInf_le hB hy, le_csSup hA hy⟩,
    fun hy => le_antisymm ((hmono hy.2).trans hbP.le) (haP.ge.trans (hmono hy.1))⟩
  refine ⟨aP, bP, le_csSup hA haP,
    fun y hy => lt_of_le_of_ne ((hmono hy.le).trans haP.le) fun hz =>
      (hS₀ ▸ (show y ∈ S₀ from hz)).1.not_gt hy,
    fun _ hy => hS₀.symm.subset hy,
    fun y hy => lt_of_le_of_ne (hbP.ge.trans (hmono hy.le)) fun hz =>
      (hS₀ ▸ (show y ∈ S₀ from hz.symm)).2.not_gt hy⟩

private lemma tendsto_optTradeSym_atBot {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) : Tendsto (optTradeSym M P) atBot atBot := by
  let n := optTradeSym M P; obtain ⟨aP, _, _, hneg, _, _⟩ := exists_trade_thresholds hK hP
  have hmono := monotone_optTradeSym hK hP; by_contra hnt
  obtain ⟨B, hB⟩ : ∃ B, ∀ N, ∃ y ≤ N, B < n y := by simpa [tendsto_atBot_atBot] using hnt
  have hbdd : BddBelow (range n) :=
    ⟨B, fun _ ⟨y, hy⟩ => let ⟨_, ha, hBa⟩ := hB y; hy ▸ hBa.le.trans (hmono ha)⟩
  have ht := tendsto_atBot_ciInf hmono hbdd; let L := ⨅ y, n y
  have hL : L < 0 := (ciInf_le hbdd (aP - 1)).trans_lt (hneg (aP - 1) (by linarith))
  have hid : Tendsto (fun y : ℝ => y) atBot (𝓝 ((M.K : ℝ) * M.γc * L + deriv P L)) :=
    ((tendsto_const_nhds.mul ht).add (((continuousOn_deriv_of_ps hP.1).continuousAt
      (isOpen_compl_singleton.mem_nhds hL.ne)).tendsto.comp ht)).congr'
      ((eventually_lt_atBot aP).mono fun y hy => optTradeSym_foc hK hP (hneg y hy).ne)
  linarith [le_of_tendsto hid (eventually_le_atBot ((M.K : ℝ) * M.γc * L + deriv P L - 1))]

private lemma tendsto_optTradeSym_atTop {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) : Tendsto (optTradeSym M P) atTop atTop := by
  let n := optTradeSym M P; obtain ⟨_, bP, _, _, _, hpos⟩ := exists_trade_thresholds hK hP
  have hmono := monotone_optTradeSym hK hP; by_contra hnt
  obtain ⟨B, hB⟩ : ∃ B, ∀ N, ∃ y ≥ N, n y < B := by simpa [tendsto_atTop_atTop] using hnt
  have hbdd : BddAbove (range n) :=
    ⟨B, fun _ ⟨y, hy⟩ => let ⟨_, ha, haB⟩ := hB y; hy ▸ (hmono ha).trans haB.le⟩
  have ht := tendsto_atTop_ciSup hmono hbdd; let L := ⨆ y, n y
  have hL : 0 < L := (hpos (bP + 1) (by linarith)).trans_le (le_ciSup hbdd (bP + 1))
  have hid : Tendsto (fun y : ℝ => y) atTop (𝓝 ((M.K : ℝ) * M.γc * L + deriv P L)) :=
    ((tendsto_const_nhds.mul ht).add (((continuousOn_deriv_of_ps hP.1).continuousAt
      (isOpen_compl_singleton.mem_nhds hL.ne')).tendsto.comp ht)).congr'
      ((eventually_gt_atTop bP).mono fun y hy => optTradeSym_foc hK hP (hpos y hy).ne')
  linarith [ge_of_tendsto hid (eventually_ge_atTop ((M.K : ℝ) * M.γc * L + deriv P L + 1))]

private lemma optTradeSym_symMarginal_cancel {M : Params} (hK : 1 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) {n : ℝ} (hn : n ≠ 0) :
    optTradeSym M P ((M.K : ℝ) * M.γc * n + deriv P n) = n := by
  have hcont := continuous_optTradeSym hK hP
  have hsurj : Function.Surjective (optTradeSym M P) := fun m => by
    obtain ⟨y₁, hy₁⟩ := ((tendsto_optTradeSym_atBot hK hP).eventually (eventually_le_atBot m)).exists
    obtain ⟨y₂, hy₂⟩ := ((tendsto_optTradeSym_atTop hK hP).eventually (eventually_ge_atTop m)).exists
    have hmn : optTradeSym M P (min y₁ y₂) ≤ m :=
      (monotone_optTradeSym hK hP (min_le_left _ _)).trans hy₁
    have hmx : m ≤ optTradeSym M P (max y₁ y₂) :=
      hy₂.trans (monotone_optTradeSym hK hP (le_max_right _ _))
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (min_le_max (a := y₁) (b := y₂))
      hcont.continuousOn ⟨hmn, hmx⟩
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hsurj n
  have hfoc := optTradeSym_foc hK hP (by rwa [hy])
  rw [hy] at hfoc
  rw [hfoc, hy]

private lemma sum_swap_two_eq {K : ℕ} {k0 k1 : Fin K} (hk01 : k0 ≠ k1) {n₁ n₂ nbar : ℝ}
    (g : ℝ → ℝ) (hg : g n₁ + g n₂ = 2 * g nbar) :
    ∑ k : Fin K, g (if k = k0 then n₁ else if k = k1 then n₂ else nbar) = ∑ _k : Fin K, g nbar := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin K, g (if k = k0 then n₁ else if k = k1 then n₂ else nbar) - g nbar =
      (if k = k0 then g n₁ - g nbar else 0) + (if k = k1 then g n₂ - g nbar else 0) := fun k => by
    by_cases h0 : k = k0
    · subst h0; simp [hk01]
    · by_cases h1 : k = k1
      · subst h1; simp [h0]
      · simp [h0, h1]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  linarith

private lemma nonneg_secondDeriv_of_admissible {M : Params} (hK : 2 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) {n : ℝ} (hn : n ≠ 0) : 0 ≤ deriv (deriv P) n := by
  let y := (M.K : ℝ) * M.γc * n + deriv P n
  have hy_eq := optTradeSym_symMarginal_cancel (by omega) hP hn
  have hmax_n : IsClientMax M (fun _ => P) y (fun _ => n) := by
    have := isClientMax_optTradeSym (by omega) hP y
    rwa [hy_eq] at this
  let k0 : Fin M.K := ⟨0, by omega⟩
  let k1 : Fin M.K := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
  let φ : ℝ → ℝ := fun t => -(P (n + t) + P (n - t))
  have hφ_max : ∀ t : ℝ, φ t ≤ φ 0 := fun t => by
    let w : Fin M.K → ℝ := fun k => if k = k0 then n + t else if k = k1 then n - t else n
    have hsum_w : ∑ k : Fin M.K, w k = ∑ _ : Fin M.K, n :=
      sum_swap_two_eq hk01 id (by dsimp only [id]; ring)
    have hle := hmax_n w
    simp only [clientObj, hsum_w] at hle
    have hP_diff : ∑ k : Fin M.K, P (w k) - ∑ _ : Fin M.K, P n = P (n + t) + P (n - t) - 2 * P n := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin M.K, P (w k) - P n =
          (if k = k0 then P (n + t) - P n else 0) + (if k = k1 then P (n - t) - P n else 0) := fun k => by
        dsimp only [w]
        by_cases h0 : k = k0
        · subst h0; simp [hk01]
        · by_cases h1 : k = k1
          · subst h1; simp [h0]
          · simp [h0, h1]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    dsimp only [φ]; rw [add_zero, sub_zero]; linarith
  -- Compute `φ'(t)` for `|t| < |n|` and `φ''(0) = -2 * deriv (deriv P) n ≤ 0`
  let δ := |n|
  have hδ : 0 < δ := abs_pos.mpr hn
  have hφ_der : ∀ t ∈ Ioo (-δ) δ, HasDerivAt φ (deriv P (n - t) - deriv P (n + t)) t := fun t ht => by
    have h1 : n + t ≠ 0 := by
      intro h; have hte : |t| = |n| := by rw [show t = -n by linarith, abs_neg]
      linarith [abs_lt.mpr ht, show δ = |n| from rfl]
    have h2 : n - t ≠ 0 := by
      intro h; have hte : |t| = |n| := by rw [show t = n by linarith]
      linarith [abs_lt.mpr ht, show δ = |n| from rfl]
    have hd1 : HasDerivAt (fun s => P (n + s)) (deriv P (n + t)) t := by
      have hc := (diffAt_of_ps hP.1 h1).hasDerivAt.comp t ((hasDerivAt_id' t).const_add n)
      exact hc.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s => P (n - s)) (-deriv P (n - t)) t := by
      have hc := (diffAt_of_ps hP.1 h2).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub n)
      exact hc.congr_deriv (by ring)
    have hd := (hd1.add hd2).neg
    exact hd.congr_deriv (by ring)
  have hP'_diff : DifferentiableAt ℝ (deriv P) n :=
    ((contDiffOn_deriv_of_ps hP.1).differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hn)
  have hφ'_der : HasDerivAt (fun t => deriv P (n - t) - deriv P (n + t)) (-2 * deriv (deriv P) n) 0 := by
    have hd1 : HasDerivAt (fun s => deriv P (n - s)) (-deriv (deriv P) n) 0 := by
      have h0 : HasDerivAt (deriv P) (deriv (deriv P) n) (n - 0) := by simpa using hP'_diff.hasDerivAt
      exact (h0.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_sub n)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s => deriv P (n + s)) (deriv (deriv P) n) 0 := by
      have h0 : HasDerivAt (deriv P) (deriv (deriv P) n) (n + 0) := by simpa using hP'_diff.hasDerivAt
      exact (h0.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add n)).congr_deriv (by ring)
    exact (hd1.sub hd2).congr_deriv (by ring)
  -- If `deriv (deriv P) n < 0`, then `φ''(0) > 0`, so `φ'(t) > 0` for small `t > 0`, contradicting `φ t ≤ φ 0`
  by_contra hlt; push Not at hlt
  have hpos : 0 < -2 * deriv (deriv P) n := by linarith
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * (deriv P (n - t) - deriv P (n + t))) (𝓝[>] 0)
      (𝓝 (-2 * deriv (deriv P) n)) := by
    have h1 := hφ'_der.tendsto_slope_zero_right
    simpa [sub_zero, add_zero, smul_eq_mul] using h1
  have hev : ∀ᶠ t in 𝓝[>] 0, 0 < deriv P (n - t) - deriv P (n + t) := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t ht htp
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr htp)).mp ht
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
  let t₀ := min (δ / 2) (ε / 2)
  have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by linarith)
  have ht₀_lt_δ : t₀ < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht₀_lt_ε : t₀ < ε := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope φ ht₀_pos
    (fun s hs => (hφ_der s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt)
    (fun s hs => (hφ_der s ⟨by linarith [hs.1], by linarith [hs.2]⟩).differentiableAt.differentiableWithinAt)
  have hder_c : deriv φ c = deriv P (n - c) - deriv P (n + c) :=
    (hφ_der c ⟨by linarith [hc.1], by linarith [hc.2]⟩).deriv
  have hc_pos : 0 < deriv P (n - c) - deriv P (n + c) :=
    hε (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans ht₀_lt_ε) hc.1
  rw [hder_c] at hce
  have hslope_nonpos : (φ t₀ - φ 0) / (t₀ - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hφ_max t₀)) (by linarith)
  linarith

private lemma strictMonoOn_deriv_of_admissible {M : Params} (hK : 2 ≤ M.K) {P : ℝ → ℝ}
    (hP : Admissible M P) : StrictMonoOn (deriv P) {0}ᶜ := by
  have hPs := hP.1
  have hmono {s : Set ℝ} (hcv : Convex ℝ s) (hnz : s ⊆ {0}ᶜ) : MonotoneOn (deriv P) s :=
    monotoneOn_of_deriv_nonneg hcv ((continuousOn_deriv_of_ps hPs).mono hnz) (fun _ hx =>
      (((contDiffOn_deriv_of_ps hPs).differentiableOn one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds (hnz (interior_subset hx)))).differentiableWithinAt)
      fun _ hx => nonneg_secondDeriv_of_admissible hK hP (hnz (interior_subset hx))
  have hmp := hmono (convex_Ioi 0) fun _ h => (mem_Ioi.mp h).ne'
  have hmn := hmono (convex_Iio 0) fun _ h => (mem_Iio.mp h).ne
  have hno_flat {n₁ n₂ : ℝ} (hlt : n₁ < n₂) (hs : 0 < n₁ ∨ n₂ < 0) : deriv P n₁ < deriv P n₂ := by
    refine lt_of_le_of_ne (hs.elim (fun h => hmp h (h.trans hlt) hlt.le) fun h =>
      hmn (hlt.trans h) h hlt.le) fun heq => ?_
    let nbar := (n₁ + n₂) / 2; have hnbar : nbar ≠ 0 := by dsimp [nbar]; rcases hs <;> linarith
    have hseg {a b : ℝ} (ha : n₁ ≤ a) (hab : a < b) (hb : b ≤ n₂) :
        P b - P a = deriv P n₁ * (b - a) := by
      obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P hab hPs.1.continuousOn fun t ht =>
        (diffAt_of_ps hPs (by rcases hs <;> linarith [ht.1, ht.2])).differentiableWithinAt
      have hnc := ha.trans_lt hc.1; have hcn : c < n₂ := hc.2.trans_le hb
      rw [← (le_antisymm (heq ▸ hs.elim (fun h => hmp (h.trans hnc) (h.trans hlt) (le_of_lt hcn))
        fun h => hmn (lt_trans hcn h) h (le_of_lt hcn)) (hs.elim (fun h => hmp h (h.trans hnc)
        hnc.le) fun h => hmn (hlt.trans h) (lt_trans hcn h) hnc.le) : deriv P c = deriv P n₁),
        hce, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    have hbar : n₁ < nbar ∧ nbar < n₂ := by dsimp [nbar]; constructor <;> linarith
    have h1 := hseg (a := n₁) (b := nbar) le_rfl hbar.1 hbar.2.le
    have h2 := hseg (a := nbar) (b := n₂) hbar.1.le hbar.2 le_rfl
    have hP_mid : P n₁ + P n₂ = 2 * P nbar := by
      rw [show nbar - n₁ = n₂ - nbar by dsimp [nbar]; ring] at h1; linarith
    let y := (M.K : ℝ) * M.γc * nbar + deriv P nbar
    let k0 : Fin M.K := ⟨0, by omega⟩; let k1 : Fin M.K := ⟨1, by omega⟩
    let w : Fin M.K → ℝ := fun k => if k = k0 then n₁ else if k = k1 then n₂ else nbar
    have heq_J : clientObj M (fun _ => P) y w = clientObj M (fun _ => P) y (fun _ => nbar) := by
      have hw_sum : ∑ k : Fin M.K, w k = ∑ _ : Fin M.K, nbar :=
        sum_swap_two_eq (by simp [k0, k1, Fin.ext_iff]) id (by dsimp only [id, nbar]; ring)
      have hPw_sum : ∑ k : Fin M.K, P (w k) = ∑ _ : Fin M.K, P nbar :=
        sum_swap_two_eq (by simp [k0, k1, Fin.ext_iff]) P hP_mid
      simp only [clientObj, hw_sum, hPw_sum]
    have hy_eq := optTradeSym_symMarginal_cancel (by omega) hP hnbar
    have hw0 := optTradeSym_eq_of_isClientMax (by omega) hP
      (fun u => by rw [heq_J, ← hy_eq]; exact isClientMax_optTradeSym (by omega) hP y u) k0
    dsimp [w, y] at hw0; rw [hy_eq] at hw0; dsimp [nbar] at hw0; linarith
  have hcross : ∀ t < 0, ∀ s > 0, deriv P t < deriv P s := fun t ht s hs => by
    obtain ⟨aP, bP, hab, _, hzero, _⟩ := exists_trade_thresholds (by omega) hP
    have h0 (n : ℝ) : aP * n - P n - ((M.K : ℝ) * M.γc / 2) * n ^ 2 ≤ 0 := by
      simpa [scalarObj, hzero aP ⟨le_rfl, hab⟩, hPs.2.1] using
        optTradeSym_isMax_scalar (by omega) hP aP n
    have hql (S : Set ℝ) : Tendsto (fun x => aP - ((M.K : ℝ) * M.γc / 2) * x) (𝓝[S] 0) (𝓝 aP) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (continuousWithinAt_id (s := S) (x := 0)))
    have hle_t : deriv P (t / 2) ≤ aP := ge_of_tendsto (hql _)
      (eventually_of_mem (Ioo_mem_nhdsLT (show t / 2 < 0 by linarith)) fun x hx => by
        obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P hx.2 hPs.1.continuousOn
          fun u hu => (diffAt_of_ps hPs hu.2.ne).differentiableWithinAt
        rw [hPs.2.1, zero_sub, zero_sub, neg_div_neg_eq] at hce
        linarith [(div_le_iff_of_neg hx.2).mpr (by nlinarith [h0 x] :
          (aP - ((M.K : ℝ) * M.γc / 2) * x) * x ≤ P x), hno_flat (hx.1.trans hc.1) (Or.inr hc.2)])
    have hge_s : aP ≤ deriv P (s / 2) := le_of_tendsto (hql _)
      (eventually_of_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < s / 2 by linarith)) fun x hx => by
        obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P hx.1 hPs.1.continuousOn
          fun u hu => (diffAt_of_ps hPs hu.1.ne').differentiableWithinAt
        rw [hPs.2.1, sub_zero, sub_zero] at hce
        linarith [(le_div_iff₀ hx.1).mpr (by nlinarith [h0 x] : (aP - ((M.K : ℝ) * M.γc / 2) * x) * x
          ≤ P x), hno_flat (hc.2.trans hx.2) (Or.inl hc.1)])
    have hlt1 : deriv P t < deriv P (t / 2) := hno_flat (by linarith) (Or.inr (by linarith))
    have hlt2 : deriv P (s / 2) < deriv P s := hno_flat (by linarith) (Or.inl (by linarith))
    linarith
  intro n₁ hn₁ n₂ hn₂ hlt
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn₁) with h1 | h1
  · rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn₂) with h2 | h2
    · exact hno_flat hlt (Or.inr h2)
    · exact hcross n₁ h1 n₂ h2
  · exact hno_flat hlt (Or.inl h1)

private lemma eq_integral_of_eqOn_deriv {P p : ℝ → ℝ} (hPs : IsPriceSchedule P)
    (hp_sm : StrictMonoOn p {0}ᶜ) (hp_cont : ContinuousOn p {0}ᶜ)
    (hp_eq : Set.EqOn (deriv P) p {0}ᶜ) (n : ℝ) :
    P n = ∫ x in (0 : ℝ)..n, p x := by
  have hint_Ioo : ∀ {a b : ℝ}, a < b → (Ioo a b ⊆ {0}ᶜ) → IntervalIntegrable p volume a b := by
    intro a b hab hsub
    obtain ⟨L, hL0, hLa⟩ : ∃ L : ℝ, L ≠ 0 ∧ L < a := by
      by_cases h : a - 1 = 0
      · exact ⟨a - 2, by linarith, by linarith⟩
      · exact ⟨a - 1, h, by linarith⟩
    obtain ⟨R, hR0, hRb⟩ : ∃ R : ℝ, R ≠ 0 ∧ b < R := by
      by_cases h : b + 1 = 0
      · exact ⟨b + 2, by linarith, by linarith⟩
      · exact ⟨b + 1, h, by linarith⟩
    have hbdd : ∀ x ∈ Ioo a b, |p x| ≤ max |p L| |p R| := fun x hx => by
      have h1 : p L ≤ p x := (hp_sm (mem_compl_singleton_iff.mpr hL0) (hsub hx) (hLa.trans hx.1)).le
      have h2 : p x ≤ p R := (hp_sm (hsub hx) (mem_compl_singleton_iff.mpr hR0) (hx.2.trans hRb)).le
      rw [abs_le]
      exact ⟨by linarith [neg_le_abs (p L), le_max_left |p L| |p R|],
             by linarith [le_abs_self (p R), le_max_right |p L| |p R|]⟩
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact Integrable.of_bound ((hp_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo)
      (max |p L| |p R|) ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
        rw [Real.norm_eq_abs]; exact hbdd x hx)
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hn.le hPs.1.continuousOn
      (fun x hx => by
        have hne : x ≠ 0 := hx.2.ne
        rw [← hp_eq (mem_compl_singleton_iff.mpr hne)]
        exact (diffAt_of_ps hPs hne).hasDerivAt)
      (hint_Ioo hn fun _ hx => mem_compl_singleton_iff.mpr hx.2.ne)
    rw [hPs.2.1, zero_sub] at hftc
    rw [intervalIntegral.integral_symm, hftc, neg_neg]
  · simp [hPs.2.1]
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hn.le hPs.1.continuousOn
      (fun x hx => by
        have hne : x ≠ 0 := hx.1.ne'
        rw [← hp_eq (mem_compl_singleton_iff.mpr hne)]
        exact (diffAt_of_ps hPs hne).hasDerivAt)
      (hint_Ioo hn fun _ hx => mem_compl_singleton_iff.mpr hx.1.ne')
    rw [hPs.2.1, sub_zero] at hftc
    exact hftc.symm

end LiqProvThm311

open LiqProvision.Oligopoly

theorem solution (M : Params) (hS : M.Standing) (h21 : M.Assumption21)
    (h37 : M.Assumption37) (p : ℝ → ℝ) (hp : IsODESol M p) (h310 : Assumption310 M p)
    (P : ℝ → ℝ) :
    IsSymNE M P ↔ ∀ n, P n = ∫ x in (0 : ℝ)..n, p x := by
  constructor
  · intro hNE
    have hODE : ODEHolds M (deriv P) := lemma_3_6 M hS h21 P hNE
    have hsolP : IsODESol M (deriv P) :=
      ⟨LiqProvThm311.strictMonoOn_deriv_of_admissible hS.1 hNE.1,
       LiqProvThm311.contDiffOn_deriv_of_ps hNE.1.1,
       hODE⟩
    obtain ⟨p₀, hp₀, huniq⟩ := theorem_3_8 M hS h21 h37
    have heq1 : Set.EqOn (deriv P) p₀ {0}ᶜ := huniq (deriv P) hsolP
    have heq2 : Set.EqOn p p₀ {0}ᶜ := huniq p hp
    have heq : Set.EqOn (deriv P) p {0}ᶜ := fun x hx => (heq1 hx).trans (heq2 hx).symm
    exact LiqProvThm311.eq_integral_of_eqOn_deriv hNE.1.1 hp.1 hp.2.1.continuousOn heq
  · intro hP
    have hfun : P = fun n => ∫ x in (0 : ℝ)..n, p x := funext hP
    rw [hfun]
    exact theorem_3_11_existence M hS h21 h37 p hp h310
