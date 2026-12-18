-- Prove2me | solution 1 for MarkovSA.thresholds_exist
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-18T06:12:53.660502+00:00
-- url     : https://prove2.me/submissions/5a4cefde-2f89-4f9f-a296-f696f0c9f8bb

import Mathlib
import Definitions.hex_75.hex_b7.Def_mm_mixing
import Definitions.hex_21.hex_7c.Def_MarkovSA_Assumption23
import Definitions.hex_21.hex_fb.Def_MarkovSA_IsSmoothingData
import Definitions.hex_7a.hex_de.Def_MarkovSA_phi2
import Definitions.hex_ff.hex_78.Def_MarkovSA_phi3
import Definitions.hex_b6.hex_06.Def_MarkovSA_Aconst
import Definitions.hex_2f.hex_77.Def_MarkovSA_Admissible
open MeasureTheory

namespace MarkovSAGroup2

open Filter Finset
open scoped Topology
open MarkovSA MarkovMixing

/-! ### Part 1: Mixing-time bounds from `Assumption23` -/

lemma mixingTime_le_of_le {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {k : ℕ} {δ : ℝ}
    (hk : distStationary P μ k ≤ δ) : mixingTime P μ δ ≤ k :=
  Nat.sInf_le hk

lemma distStationary_mixingTime_le {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ : 0 < δ) : distStationary P μ (mixingTime P μ δ) ≤ δ := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  have hdec := hchain.2.2.2.2.2
  have ht : Tendsto (fun k : ℕ => C * σ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1).const_mul C
  obtain ⟨k, hk⟩ := ((tendsto_order.mp ht).2 δ hδ).exists
  have hne : {t : ℕ | distStationary P μ t ≤ δ}.Nonempty := ⟨k, (hdec k).trans hk.le⟩
  exact Nat.sInf_mem hne

lemma mixingTime_antitone_on {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    mixingTime P μ δ₂ ≤ mixingTime P μ δ₁ :=
  mixingTime_le_of_le ((distStationary_mixingTime_le hchain hδ₁).trans hle)

lemma mixingTime_le_max_log {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ : 0 < δ) :
    (mixingTime P μ δ : ℝ) ≤ max 0 ((Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ)) := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  have hdec := hchain.2.2.2.2.2
  have hlogσ : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_one_div hσ0 hσ1)
  by_cases hδC : C ≤ δ
  · have h0 := mixingTime_le_of_le ((hdec 0).trans (by simpa using hδC))
    simp [Nat.eq_zero_of_le_zero h0]
  · push Not at hδC
    set x : ℝ := (Real.log (1 / δ) + Real.log C) / Real.log (1 / σ)
    have hx_pos : 0 < x := div_pos (by
      rw [← Real.log_mul (by positivity) hC.ne', one_div_mul_eq_div]
      exact Real.log_pos ((one_lt_div hδ).mpr hδC)) hlogσ
    have hk_le : mixingTime P μ δ ≤ ⌈x⌉₊ := by
      refine mixingTime_le_of_le ((hdec ⌈x⌉₊).trans ?_)
      have hmul := (div_le_iff₀ hlogσ).mp (Nat.le_ceil x)
      rw [one_div, Real.log_inv, one_div, Real.log_inv] at hmul
      have hexp := Real.exp_le_exp.mpr
        (show Real.log C + (⌈x⌉₊ : ℝ) * Real.log σ ≤ Real.log δ by linarith)
      rwa [Real.exp_add, Real.exp_log hC, Real.exp_nat_mul, Real.exp_log hσ0, Real.exp_log hδ]
        at hexp
    refine le_max_of_le_right
      ((Nat.cast_le.mpr hk_le).trans ((Nat.ceil_lt_add_one hx_pos.le).le.trans_eq ?_))
    rw [div_add_one hlogσ.ne', add_assoc, ← Real.log_mul hC.ne' (by positivity), mul_one_div]

lemma mixingTime_le_log_of_le_div {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ : 0 < δ) (hδC : δ ≤ C / σ) :
    (mixingTime P μ δ : ℝ) ≤ (Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ) := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  have hrhs : 0 ≤ (Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ) := by
    refine div_nonneg ?_ (Real.log_pos (one_lt_one_div hσ0 hσ1)).le
    rw [← Real.log_mul (by positivity) (by positivity), one_div_mul_eq_div]
    exact Real.log_nonneg ((one_le_div hδ).mpr hδC)
  exact (mixingTime_le_max_log hchain hδ).trans (max_eq_right hrhs).le

lemma tendsto_mul_mixingTime_nhdsGT_zero {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ) :
    Tendsto (fun δ : ℝ => δ * (mixingTime P μ δ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  set g : ℝ → ℝ := fun δ => (-(δ * Real.log δ) + δ * Real.log (C / σ)) / Real.log (1 / σ)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hm := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hi := (continuous_id.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [g] using (hm.neg.add (hi.mul_const (Real.log (C / σ)))).div_const (Real.log (1 / σ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact mul_nonneg hδ.le (Nat.cast_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hC hσ0)] with δ ⟨hδ0, hδC⟩
    exact (mul_le_mul_of_nonneg_left (mixingTime_le_log_of_le_div hchain hδ0 hδC.le) hδ0.le).trans_eq
      (by simp only [g, one_div, Real.log_inv]; ring)

lemma half_le_distStationary_zero {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) {μ : 𝒴 → ℝ} (hμ : IsDist μ) :
    (1 / 2 : ℝ) ≤ distStationary P μ 0 := by
  have hsingle (y : 𝒴) : 1 - μ y ≤ tvDist (rowDist P 0 y) μ := by
    have hpow : rowDist P 0 y = fun z => if y = z then (1 : ℝ) else 0 := by
      ext z; simp [rowDist, pow_zero, Matrix.one_apply]
    have hbdd : BddAbove (Set.range fun A : Finset 𝒴 => |∑ x ∈ A, rowDist P 0 y x - ∑ x ∈ A, μ x|) :=
      Set.Finite.bddAbove (Set.finite_range _)
    have hle := le_ciSup hbdd {y}
    have hval : |∑ x ∈ ({y} : Finset 𝒴), rowDist P 0 y x - ∑ x ∈ ({y} : Finset 𝒴), μ x| = 1 - μ y := by
      simp only [Finset.sum_singleton, hpow, ↓reduceIte]
      have hμ_le : μ y ≤ 1 := by
        rw [← hμ.2]
        exact Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ y)
      exact abs_of_nonneg (sub_nonneg.mpr hμ_le)
    rw [hval] at hle
    exact hle
  obtain ⟨y₁, y₂, hne⟩ := exists_pair_ne 𝒴
  have hpair : μ y₁ + μ y₂ ≤ 1 := by
    rw [← hμ.2, ← Finset.sum_pair hne]
    exact Finset.sum_le_univ_sum_of_nonneg hμ.1
  have hbdd_dist : BddAbove (Set.range fun x : 𝒴 => tvDist (rowDist P 0 x) μ) :=
    Set.Finite.bddAbove (Set.finite_range _)
  by_cases h1 : μ y₁ ≤ 1 / 2
  · exact (by linarith [hsingle y₁] : (1 / 2 : ℝ) ≤ _).trans (le_ciSup hbdd_dist y₁)
  · exact (by linarith [hsingle y₂] : (1 / 2 : ℝ) ≤ _).trans (le_ciSup hbdd_dist y₂)

lemma one_le_mixingTime {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) : 1 ≤ mixingTime P μ δ := by
  by_contra! hlt
  have h0 : mixingTime P μ δ = 0 := Nat.lt_one_iff.mp hlt
  have h1 := distStationary_mixingTime_le hchain hδ0
  rw [h0] at h1
  linarith [half_le_distStationary_zero P hchain.2.1.1]

lemma polyStep_pos {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (ξ : ℝ) (k : ℕ) :
    0 < polyStep a h ξ k :=
  div_pos ha (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hh) ξ)

lemma polyStep_antitone {a h ξ : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hξ : 0 ≤ ξ) :
    Antitone (polyStep a h ξ) := fun k₁ k₂ hk => by
  have hk₁ : 0 < (k₁ : ℝ) + h := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k₁) hh
  exact div_le_div_of_nonneg_left ha (Real.rpow_pos_of_pos hk₁ ξ)
    (Real.rpow_le_rpow hk₁.le (by linarith [(Nat.cast_le.mpr hk : (k₁ : ℝ) ≤ k₂)]) hξ)

lemma le_winSum_of_antitone {α : ℕ → ℝ} (hα0 : ∀ j, 0 ≤ α j) (hanti : Antitone α)
    {t k : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k) : α k ≤ winSum α (k - t) k := by
  rw [winSum]
  exact (hanti (Nat.sub_le k 1)).trans
    (Finset.single_le_sum (fun j _ => hα0 j) (by rw [Finset.mem_Ico]; omega))

lemma winSum_le_mul_of_antitone {α : ℕ → ℝ} (hanti : Antitone α) {t k : ℕ} (htk : t ≤ k) :
    winSum α (k - t) k ≤ (t : ℝ) * α (k - t) := by
  rw [winSum]
  refine (Finset.sum_le_sum fun j hj => hanti (Finset.mem_Ico.mp hj).1).trans_eq ?_
  rw [Finset.sum_const, Nat.card_Ico, Nat.sub_sub_self htk, nsmul_eq_mul]

lemma phi2_pos_of_smoothing {β ℓ u θ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : E → ℝ} {L : ℝ} (hsm : IsSmoothingData s L ℓ u θ β) :
    0 < phi2 β ℓ u θ := by
  rw [phi2, phi1, sub_pos]
  have hlt : β ^ 2 < (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2) := hsm.2.2.2.2.2
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  have hinv : (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2) > 0 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) :=
    Real.sqrt_pos.mpr hinv
  have hmul : β ^ 2 * ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) < 1 := by
    have h1 : 0 < (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2) := hinv
    have h2 : (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2) * ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) = 1 := by
      field_simp [(by positivity : 1 + θ * ℓ ^ 2 ≠ 0), (by positivity : 1 + θ * u ^ 2 ≠ 0)]
    nlinarith
  have hsq : (β * Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hinv.le, one_pow]
    exact hmul
  rcases le_or_gt (β * Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2))) 0 with hle | hgt
  · linarith
  · exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

lemma phi3_pos_of_smoothing {β ℓ u θ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : E → ℝ} {L : ℝ} (hsm : IsSmoothingData s L ℓ u θ β) :
    0 < phi3 L ℓ u θ := by
  have hL : 0 < L := hsm.1.2.1
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  rw [phi3]
  positivity

lemma exists_polyStep_threshold {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {φ₂ φ₃ A : ℝ} (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hA : 0 < A)
    {a ξ : ℝ} (ha : 0 < a) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ hbar > 0, ∀ h ≥ hbar, Admissible P μ φ₂ φ₃ A a ξ h := by
  set M : ℝ := min (φ₂ / (φ₃ * A ^ 2)) (1 / (4 * A))
  have hM : 0 < M := lt_min (by positivity) (by positivity)
  have hδ0 : Tendsto (fun u : ℝ => a / u ^ ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hξ0)
  have hδ_tend : Tendsto (fun u : ℝ => a / u ^ ξ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ0
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          exact div_pos ha (Real.rpow_pos_of_pos hu ξ))
  have hm_tend : Tendsto (fun δ : ℝ => max (δ * (mixingTime P μ δ : ℝ)) δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_mixingTime_nhdsGT_zero hchain).max
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
  obtain ⟨h_bar, h_ev⟩ := Filter.eventually_atTop.mp
    (((tendsto_order.mp (hm_tend.comp hδ_tend)).2 (min (M / 2) (a / 2))
      (lt_min (half_pos hM) (half_pos ha))).and
      (((tendsto_order.mp hδ0).2 (1 / 2) (by norm_num)).and (eventually_ge_atTop (2 : ℝ))))
  let h0 : ℝ := if ξ < 1 then max (max h_bar 2) ((2 * ξ / (φ₂ * a)) ^ (1 / (1 - ξ)))
    else max h_bar 2
  have hh0_pos : 0 < h0 := by
    dsimp [h0]
    split_ifs <;> positivity
  refine ⟨h0, hh0_pos, fun h hh => ?_⟩
  have hge_hb : max h_bar 2 ≤ h := by
    dsimp [h0] at hh
    split_ifs at hh
    · exact (le_max_left _ _).trans hh
    · exact hh
  have hh_pos : 0 < h := by linarith [le_max_right h_bar 2]
  have hkey (k : ℕ) :
      polyStep a h ξ k * ((max (mixingTime P μ (polyStep a h ξ k)) 1 : ℕ) : ℝ) ≤
        min (M / 2) (a / 2) ∧
      ((max (mixingTime P μ (polyStep a h ξ k)) 1 : ℕ) : ℝ) ≤ ((k : ℝ) + h) / 2 := by
    obtain ⟨hlt, _, _⟩ := h_ev ((k : ℝ) + h)
      ((le_max_left h_bar 2).trans (hge_hb.trans (by linarith [Nat.cast_nonneg (α := ℝ) k])))
    have hδ_pos : 0 < polyStep a h ξ k := polyStep_pos ha hh_pos ξ k
    have hprod : polyStep a h ξ k *
        ((max (mixingTime P μ (polyStep a h ξ k)) 1 : ℕ) : ℝ) ≤ min (M / 2) (a / 2) := by
      rw [Nat.cast_max, Nat.cast_one, mul_max_of_nonneg _ _ hδ_pos.le, mul_one]
      exact hlt.le
    have h1 := hprod.trans (min_le_right _ _)
    have hux : ((k : ℝ) + h) ^ ξ ≤ (k : ℝ) + h := by
      have hge2 : (2 : ℝ) ≤ (k : ℝ) + h := by
        linarith [le_max_right h_bar 2, Nat.cast_nonneg (α := ℝ) k]
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hξ1
    nth_rw 1 [polyStep] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) ξ)] at h1
    exact ⟨hprod, by nlinarith⟩
  have hratio (k t : ℕ) (ht_max : t ≤ max (mixingTime P μ (polyStep a h ξ k)) 1)
      (htk : t ≤ k) : polyStep a h ξ (k - t) ≤ 2 * polyStep a h ξ k := by
    have hu_pos : 0 < (k : ℝ) + h := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hh_pos
    have hsub_ge : ((k : ℝ) + h) / 2 ≤ ((k - t : ℕ) : ℝ) + h := by
      rw [Nat.cast_sub htk]; linarith [(Nat.cast_le.mpr ht_max).trans (hkey k).2]
    refine (div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos (half_pos hu_pos) ξ)
      (Real.rpow_le_rpow (half_pos hu_pos).le hsub_ge hξ0.le)).trans ?_
    rw [Real.div_rpow hu_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_div_eq_mul_div, mul_comm,
      mul_div_assoc, ← polyStep]
    refine mul_le_mul_of_nonneg_right ?_ (polyStep_pos ha hh_pos ξ k).le
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hξ1
  have hα0_lt : polyStep a h ξ 0 < 1 / 2 := by
    have h0_ev := (h_ev h ((le_max_left h_bar 2).trans hge_hb)).2.1
    simpa [polyStep] using h0_ev
  have ht1 : ∀ k, 1 ≤ stepMix P μ (polyStep a h ξ) k := fun k => by
    have hk_pos : 0 < polyStep a h ξ k := polyStep_pos ha hh_pos ξ k
    have hk_lt : polyStep a h ξ k < 1 / 2 :=
      (polyStep_antitone ha.le hh_pos hξ0.le (Nat.zero_le k)).trans_lt hα0_lt
    exact one_le_mixingTime hchain hk_pos hk_lt
  refine ⟨⟨polyStep_antitone ha.le hh_pos hξ0.le, fun k htk => ?_⟩, ht1,
    fun k htk => hratio k _ (le_max_left _ _) htk, fun hξ_lt => ?_⟩
  · set tm : ℕ := max (mixingTime P μ (polyStep a h ξ k)) 1
    have htk' : mixingTime P μ (polyStep a h ξ k) ≤ k := htk
    have htm_eq : tm = stepMix P μ (polyStep a h ξ) k := max_eq_left (ht1 k)
    have htm_le_k : tm ≤ k := by rw [htm_eq]; exact htk'
    have hkey1 : polyStep a h ξ k * (tm : ℝ) ≤ M / 2 := (hkey k).1.trans (min_le_left _ _)
    have hw : winSum (polyStep a h ξ) (k - tm) k ≤ M :=
      (winSum_le_mul_of_antitone (polyStep_antitone ha.le hh_pos hξ0.le) htm_le_k).trans
        ((mul_le_mul_of_nonneg_left (hratio k tm le_rfl htm_le_k) (Nat.cast_nonneg _)).trans
          (by linarith))
    rwa [htm_eq] at hw
  · dsimp [h0] at hh
    rw [if_pos hξ_lt] at hh
    exact (le_max_right _ _).trans hh

theorem thresholds_exist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β) :
    (∀ δ : ℝ, 0 < δ → δ ≤ C / σ →
      (MarkovMixing.mixingTime P μ δ : ℝ) ≤ (Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ)) ∧
    (∃ αbar : ℝ, 0 < αbar ∧ αbar < 1 ∧ ∀ a : ℝ, 0 < a → a < αbar →
      a * (MarkovMixing.mixingTime P μ a : ℝ) ≤ min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))) ∧
    (∀ a : ℝ, 0 < a → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h) ∧
    (∀ ξ : ℝ, 0 < ξ → ξ < 1 → ∀ a : ℝ, 0 < a →
      ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a ξ h) := by
  have hφ₂ : 0 < phi2 β ℓ u θ := phi2_pos_of_smoothing hsm
  have hφ₃ : 0 < phi3 L ℓ u θ := phi3_pos_of_smoothing hsm
  have hA : 0 < Aconst A₁ A₂ := by dsimp [Aconst]; linarith
  refine ⟨fun δ hδ0 hδC => mixingTime_le_log_of_le_div hchain hδ0 hδC, ?_,
    fun a ha => exists_polyStep_threshold hchain hφ₂ hφ₃ hA ha zero_lt_one le_rfl,
    fun ξ hξ0 hξ1 a ha => exists_polyStep_threshold hchain hφ₂ hφ₃ hA ha hξ0 hξ1.le⟩
  set M : ℝ := min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))
  have hM : 0 < M := lt_min (by positivity) (by positivity)
  obtain ⟨u0, hu0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_order.mp (tendsto_mul_mixingTime_nhdsGT_zero hchain)).2 M hM)
  refine ⟨min u0 (1 / 2), lt_min hu0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun a ha0 ha => (hu ⟨ha0, ha.trans_le (min_le_left _ _)⟩).le⟩

end MarkovSAGroup2

section
open MarkovSA

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    [Nontrivial 𝒴] (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β) :
    (∀ δ : ℝ, 0 < δ → δ ≤ C / σ →
      (MarkovMixing.mixingTime P μ δ : ℝ) ≤ (Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ)) ∧
    (∃ αbar : ℝ, 0 < αbar ∧ αbar < 1 ∧ ∀ a : ℝ, 0 < a → a < αbar →
      a * (MarkovMixing.mixingTime P μ a : ℝ) ≤ min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))) ∧
    (∀ a : ℝ, 0 < a → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h) ∧
    (∀ ξ : ℝ, 0 < ξ → ξ < 1 → ∀ a : ℝ, 0 < a →
      ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a ξ h) :=
  MarkovSAGroup2.thresholds_exist P μ C σ hchain β A₁ A₂ hA₁ hA₂ s L ℓ u θ hsm

end
