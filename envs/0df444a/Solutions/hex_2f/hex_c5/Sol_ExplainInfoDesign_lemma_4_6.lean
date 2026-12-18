-- Prove2me | solution 1 for ExplainInfoDesign.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:18:20.296694+00:00
-- url     : https://prove2.me/submissions/86701f05-f1a6-4d93-9926-ca5ae5c2cf38

import Mathlib
import Theorems.hex_d5.hex_40.Thm_ExplainInfoDesign_convex_part_support
import Theorems.hex_fb.hex_84.Thm_ExplainInfoDesign_rect_scheme_of_boxes
open MeasureTheory Set ExplainInfoDesign


namespace F46

noncomputable def dd (x : ℝ) : ℝ := min x (1 - x)
noncomputable def cc (x : ℝ) : ℤ := Int.clog 2 (dd x)
noncomputable def kap (x : ℝ) : ℤ := if x ≤ 1 / 2 then cc x else -cc x - 1
def cj (j : ℤ) : ℤ := if j ≤ -1 then j else -j - 1
noncomputable def len (j : ℤ) : ℝ := (2 : ℝ) ^ (cj j)
noncomputable def lo (M : ℝ) (j : ℤ) : ℝ := if j ≤ -1 then 0 else 1 - M * len j
noncomputable def hi (M : ℝ) (j : ℤ) : ℝ := if j ≤ -1 then M * len j else 1
noncomputable def thr (j : ℤ) : ℝ := if j ≤ -1 then (2 / 3) * (2 : ℝ) ^ j else 1 - (1 / 3) * (2 : ℝ) ^ (-j)

lemma dd_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < dd x := by
  unfold dd; exact lt_min h0 (by linarith)

lemma dd_le_half (x : ℝ) : dd x ≤ 1 / 2 := by
  unfold dd
  rcases le_total x (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

lemma dd_le_left (x : ℝ) : dd x ≤ x := min_le_left _ _
lemma dd_le_right (x : ℝ) : dd x ≤ 1 - x := min_le_right _ _

lemma dd_lo {x : ℝ} (h : x ≤ 1 / 2) : dd x = x := by
  unfold dd; exact min_eq_left (by linarith)

lemma dd_hi {x : ℝ} (h : ¬ x ≤ 1 / 2) : dd x = 1 - x := by
  unfold dd; exact min_eq_right (by linarith)

lemma cc_upper (x : ℝ) : dd x ≤ (2 : ℝ) ^ cc x := by
  have := Int.self_le_zpow_clog (R := ℝ) (b := 2) (by norm_num) (dd x)
  simpa [cc] using this

lemma cc_lower {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : (2 : ℝ) ^ cc x / 2 < dd x := by
  have := Int.zpow_pred_clog_lt_self (R := ℝ) (b := 2) (by norm_num) (dd_pos h0 h1)
  have e : ((2 : ℕ) : ℝ) ^ (Int.clog 2 (dd x) - 1) = (2 : ℝ) ^ cc x / 2 := by
    rw [zpow_sub_one₀ (by norm_num)]; simp [cc, div_eq_mul_inv]
  rw [e] at this; exact this

lemma cc_le {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : cc x ≤ -1 := by
  by_contra hc
  push Not at hc
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ cc x := one_le_zpow₀ (by norm_num) (by omega)
  have := cc_lower h0 h1
  have := dd_le_half x
  linarith

lemma cj_kap {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : cj (kap x) = cc x := by
  have := cc_le h0 h1
  unfold kap cj
  split_ifs <;> omega

lemma kap_le_iff {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : kap x ≤ -1 ↔ x ≤ 1 / 2 := by
  have := cc_le h0 h1
  unfold kap
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => this⟩
  · constructor
    · intro h'; omega
    · intro h'; exact absurd h' h

lemma len_pos (j : ℤ) : 0 < len j := by unfold len; positivity

lemma len_le_two_dd {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : len (kap x) ≤ 2 * dd x := by
  unfold len; rw [cj_kap h0 h1]; have := cc_lower h0 h1; linarith

lemma lo_le_hi {M : ℝ} (hM : 0 ≤ M) (j : ℤ) : lo M j ≤ hi M j := by
  have := len_pos j
  unfold lo hi; split_ifs
  · positivity
  · nlinarith

lemma hi_sub_lo (M : ℝ) (j : ℤ) : hi M j - lo M j = M * len j := by
  unfold lo hi; split_ifs <;> ring

lemma mem_cell {M x θ : ℝ} (h0 : 0 < x) (h1 : x < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hM : 0 ≤ M) (ha : θ ≤ M * x) (hb : 1 - θ ≤ M * (1 - x)) :
    lo M (kap x) ≤ θ ∧ θ ≤ hi M (kap x) := by
  have hu := cc_upper x
  by_cases hx : x ≤ 1 / 2
  · have hk : kap x ≤ -1 := (kap_le_iff h0 h1).2 hx
    have hl : len (kap x) = (2 : ℝ) ^ cc x := by unfold len; rw [cj_kap h0 h1]
    unfold lo hi; rw [if_pos hk, if_pos hk, hl]
    rw [dd_lo hx] at hu
    exact ⟨hθ0, ha.trans (mul_le_mul_of_nonneg_left hu hM)⟩
  · have hk : ¬ kap x ≤ -1 := fun h => hx ((kap_le_iff h0 h1).1 h)
    have hl : len (kap x) = (2 : ℝ) ^ cc x := by unfold len; rw [cj_kap h0 h1]
    unfold lo hi; rw [if_neg hk, if_neg hk, hl]
    rw [dd_hi hx] at hu
    have := mul_le_mul_of_nonneg_left hu hM
    exact ⟨by linarith, hθ1⟩

lemma thr_mono {j j' : ℤ} (h : j ≤ j') : thr j ≤ thr j' := by
  unfold thr
  split_ifs with h1 h2 h2
  · have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) h; linarith
  · have a1 : (2 : ℝ) ^ j ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h1
    have a2 : (2 : ℝ) ^ (-j') ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have a3 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [a3] at a1
    linarith
  · omega
  · have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show -j' ≤ -j by omega); linarith

lemma thr_succ {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : x + dd x / 3 ≤ thr (kap x + 1) := by
  have hc := cc_le h0 h1
  have hl := cc_lower h0 h1
  have hu := cc_upper x
  have hh := dd_le_half x
  by_cases hx : x ≤ 1 / 2
  · rw [dd_lo hx] at hl hu ⊢
    unfold kap thr; rw [if_pos hx]
    split_ifs with h
    · rw [zpow_add_one₀ (by norm_num)]; linarith
    · have : cc x + 1 = 0 := by omega
      have e : -(cc x + 1) = 0 := by omega
      rw [e]; norm_num; linarith
  · rw [dd_hi hx] at hl hu ⊢
    unfold kap thr; rw [if_neg hx]
    rw [if_neg (by omega)]
    have : -(-cc x - 1 + 1) = cc x := by ring
    rw [this]; linarith

lemma thr_pred {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : thr (kap x - 1) ≤ x - dd x / 3 := by
  have hc := cc_le h0 h1
  have hl := cc_lower h0 h1
  have hu := cc_upper x
  have hh := dd_le_half x
  by_cases hx : x ≤ 1 / 2
  · rw [dd_lo hx] at hl hu hh ⊢
    unfold kap thr; rw [if_pos hx, if_pos (by omega), zpow_sub_one₀ (by norm_num)]
    linarith
  · rw [dd_hi hx] at hl hu hh ⊢
    unfold kap thr; rw [if_neg hx]
    split_ifs with h
    · have : cc x = -1 := by omega
      have e : -cc x - 1 - 1 = -1 := by omega
      rw [e]; norm_num; linarith
    · have : -(-cc x - 1 - 1) = cc x + 2 := by ring
      rw [this, zpow_add₀ (by norm_num)]; norm_num; linarith

lemma sep {x x' : ℝ} (h0 : 0 < x) (h1 : x < 1) (h0' : 0 < x') (h1' : x' < 1)
    (h : kap x + 2 ≤ kap x') : x + dd x / 3 ≤ x' - dd x' / 3 :=
  (thr_succ h0 h1).trans ((thr_mono (by omega)).trans (thr_pred h0' h1'))

end F46

namespace F46

lemma topn_aux {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (n : ℕ) : ∀ (k : ℕ) (S : Finset ι),
    S.card = n + k → (∀ i ∈ S, 0 ≤ f i) →
    ∃ A ⊆ S, A.card = n ∧ (n : ℝ) * ∑ i ∈ S, f i ≤ S.card * ∑ i ∈ A, f i := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    exact ⟨S, subset_rfl, by omega, by rw [hS]; simp⟩
  | succ k ih =>
    intro S hS hf
    have hne : S.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image f hne
    have hcard : (S.erase a).card = n + k := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨A, hA, hAc, hAs⟩ :=
      ih (S.erase a) hcard (fun i hi => hf i (Finset.mem_of_mem_erase hi))
    refine ⟨A, hA.trans (Finset.erase_subset _ _), hAc, ?_⟩
    have hsum : ∑ i ∈ S, f i = f a + ∑ i ∈ S.erase a, f i := (Finset.add_sum_erase _ _ ha).symm
    have hfa : (S.card : ℝ) * f a ≤ ∑ i ∈ S, f i := by
      have := Finset.card_nsmul_le_sum S f (f a) (fun i hi => hmin i hi)
      simpa [nsmul_eq_mul] using this
    have hA0 : 0 ≤ ∑ i ∈ A, f i :=
      Finset.sum_nonneg fun i hi => hf i ((hA.trans (Finset.erase_subset _ _)) hi)
    rw [hcard] at hAs
    rw [hS] at hfa ⊢
    push_cast at hfa hAs ⊢
    simp only [← add_assoc] at hfa ⊢
    set T := ∑ i ∈ S, f i
    set R := ∑ i ∈ S.erase a, f i
    set B := ∑ i ∈ A, f i
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hk0 : (0 : ℝ) ≤ k := by positivity
    rcases Nat.eq_zero_or_pos (n + k) with h0 | hpos
    · have : (n : ℝ) = 0 := by exact_mod_cast (show n = 0 by omega)
      rw [this]; simp; positivity
    · have hp : (0 : ℝ) < n + k := by exact_mod_cast hpos
      have key : (n + k) * (n * T) ≤ (n + k) * ((n + k + 1) * B) := by
        have e1 : (n + k + 1) * (n * T) = n * ((n + k + 1) * f a) + (n + k + 1) * (n * R) := by
          rw [hsum]; ring
        have e2 : n * ((n + k + 1) * f a) ≤ n * T := mul_le_mul_of_nonneg_left hfa hn0
        have e3 : (n + k + 1) * (n * R) ≤ (n + k + 1) * ((n + k) * B) :=
          mul_le_mul_of_nonneg_left hAs (by positivity)
        nlinarith
      exact le_of_mul_le_mul_left key hp

lemma topn {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (S : Finset ι) (hf : ∀ i ∈ S, 0 ≤ f i)
    (n : ℕ) (hn : n ≤ S.card) :
    ∃ A ⊆ S, A.card = n ∧ (n : ℝ) * ∑ i ∈ S, f i ≤ S.card * ∑ i ∈ A, f i :=
  topn_aux f n (S.card - n) S (by omega) hf

lemma pigeon {ι β : Type*} [DecidableEq β] [Nonempty β] (A : Finset ι) (p : ι → β) (W : ι → ℝ)
    (hW : ∀ i ∈ A, 0 ≤ W i) :
    ∃ q : β, ∑ i ∈ A, W i ≤ (A.image p).card * ∑ i ∈ A with p i = q, W i := by
  rcases (A.image p).eq_empty_or_nonempty with h | h
  · have : A = ∅ := by simpa using h
    subst this
    exact ⟨Classical.arbitrary β, by simp⟩
  · obtain ⟨q, hq, hmax⟩ := (A.image p).exists_max_image (fun q => ∑ i ∈ A with p i = q, W i) h
    refine ⟨q, ?_⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := A.image p)
      (fun i hi => Finset.mem_image_of_mem p hi)]
    have := Finset.sum_le_card_nsmul (A.image p) (fun q => ∑ i ∈ A with p i = q, W i) _ hmax
    simpa [nsmul_eq_mul] using this

lemma four_pow_ge (m : ℕ) (hm : 2 ≤ m) : 6 * m + 2 ≤ 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

lemma two_mul_le_four_pow (m : ℕ) : 2 * m ≤ 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega

lemma arith (m : ℕ) (hm : 1 ≤ m) (K t : ℕ) (ht1 : t ≤ K / (2 * m + 1)) (ht2 : t ≤ 2 ^ m) :
    3 ^ m * (K / (1 + 4 ^ m)) * t + 2 ^ m * (K / (2 * m + 1)) ≤
      2 ^ m * 3 ^ m * (K / (2 * m + 1)) := by
  set N := K / (1 + 4 ^ m) with hN
  set n := K / (2 * m + 1) with hn
  set a := 2 ^ m with ha
  set b := 3 ^ m with hb
  have hab : a ≤ b := Nat.pow_le_pow_left (by norm_num) m
  have hNK : N * (1 + 4 ^ m) ≤ K := Nat.div_mul_le_self K _
  have h4 : 2 * m + 1 ≤ 1 + 4 ^ m := by
    have := two_mul_le_four_pow m
    omega
  have hNn : N ≤ n := by
    rw [hn, Nat.le_div_iff_mul_le (by omega)]
    exact (Nat.mul_le_mul_left N h4).trans hNK
  by_cases hna : n < a
  · have h1 : b * N * t ≤ b * N * n := Nat.mul_le_mul_left _ ht1
    have h2 : a * n ≤ b * n := Nat.mul_le_mul_right _ hab
    have h3 : b * (N + 1) * n ≤ b * a * n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have : b * N * n + b * n = b * (N + 1) * n := by ring
    calc b * N * t + a * n ≤ b * N * n + b * n := by omega
      _ ≤ a * b * n := by rw [this]; linarith [h3, show b * a * n = a * b * n by ring]
  · push Not at hna
    have h1 : b * N * t ≤ b * N * a := Nat.mul_le_mul_left _ ht2
    have key : b * N + n ≤ b * n := by
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · have : m = 1 := by omega
        subst this
        simp only [pow_one] at hb ha hn hN hna ⊢
        rw [hb]
        omega
      · have h3 : 3 * N ≤ n := by
          rw [hn, Nat.le_div_iff_mul_le (by omega)]
          have := four_pow_ge m hm2
          calc 3 * N * (2 * m + 1) = N * (6 * m + 3) := by ring
            _ ≤ N * (1 + 4 ^ m) := Nat.mul_le_mul_left _ (by omega)
            _ ≤ K := hNK
        have hb3 : 3 ≤ b := by
          rw [hb]; calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        have : 3 * (b * N) ≤ b * n := by
          calc 3 * (b * N) = b * (3 * N) := by ring
            _ ≤ b * n := Nat.mul_le_mul_left _ h3
        nlinarith
    calc b * N * t + a * n ≤ b * N * a + a * n := by omega
      _ = a * (b * N + n) := by ring
      _ ≤ a * (b * n) := Nat.mul_le_mul_left _ key
      _ = a * b * n := by ring

end F46

namespace F46

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]

lemma sig_le_one {K : ℕ} (π : Scheme E K) (s : Fin K) (θ : E) : π.sig s θ ≤ 1 := by
  have h := π.sum_sig θ
  rw [← h]
  exact Finset.single_le_sum (f := fun i => π.sig i θ) (fun i _ => π.sig_nonneg i θ)
    (Finset.mem_univ s)

lemma sig_integrable {K : ℕ} (F : Measure E) [IsFiniteMeasure F] (π : Scheme E K) (s : Fin K) :
    Integrable (π.sig s) F := by
  refine (integrable_const (1 : ℝ)).mono' (π.measurable_sig s).aestronglyMeasurable
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [π.sig_nonneg s θ], sig_le_one π s θ⟩

lemma sigProb_nonneg {K : ℕ} (F : Measure E) (π : Scheme E K) (s : Fin K) :
    0 ≤ sigProb F π s := integral_nonneg (π.sig_nonneg s)

lemma postMean_mem [FiniteDimensional ℝ E] {K : ℕ} (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) [IsFiniteMeasure F] (hF : F Θᶜ = 0) (π : Scheme E K) (s : Fin K)
    (hp : 0 < sigProb F π s) : postMean F π s ∈ Θ := by
  set f : E → NNReal := fun θ => Real.toNNReal (π.sig s θ) with hf
  have hfm : Measurable f := (π.measurable_sig s).real_toNNReal
  set μ : Measure E := F.withDensity (fun θ => (f θ : ENNReal)) with hμ
  have hμfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (sig_integrable F π s).hasFiniteIntegral
  have hint : ∫ θ, θ ∂μ = ∫ θ, π.sig s θ • θ ∂F := by
    rw [hμ, integral_withDensity_eq_integral_smul hfm]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [hf, NNReal.smul_def, Real.coe_toNNReal _ (π.sig_nonneg s θ)]
  have hmass : (μ univ).toReal = sigProb F π s := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold sigProb
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (π.sig_nonneg s))
      (π.measurable_sig s).aestronglyMeasurable]
    congr 1
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0] at hmass
    simp at hmass
    linarith
  have hae : ∀ᵐ θ ∂μ, θ ∈ Θ := by
    rw [hμ, ae_withDensity_iff (by fun_prop)]
    have : ∀ᵐ θ ∂F, θ ∈ Θ := by
      rw [ae_iff]; exact hF
    filter_upwards [this] with θ h _ using h
  have hbdd : ∃ C, ∀ θ ∈ Θ, ‖θ‖ ≤ C := hΘk.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hbdd
  have hiμ : Integrable (fun θ : E => θ) μ := by
    refine Integrable.of_bound (C := C) aestronglyMeasurable_id ?_
    filter_upwards [hae] with θ h using hC θ h
  haveI : NeZero μ := ⟨hμ0⟩
  have := Convex.average_mem hΘc hΘk.isClosed hae hiμ
  rw [average_eq, hint, measureReal_def, hmass] at this
  exact this

lemma unifCube_prob (m : ℕ) : IsProbabilityMeasure (unifCube m) :=
  ⟨by simp [unifCube, cube, Real.volume_Icc_pi]⟩

lemma unifCube_null (m : ℕ) : unifCube m (cube m)ᶜ = 0 := by
  show (volume.restrict (cube m)) (cube m)ᶜ = 0
  have hmeas : MeasurableSet (cube m) := measurableSet_Icc
  rw [Measure.restrict_apply hmeas.compl, compl_inter_self, measure_empty]

lemma mean_mem_cube (m : ℕ) {K : ℕ} (π : Scheme (Fin m → ℝ) K) (s : Fin K)
    (hs : 0 < sigProb (unifCube m) π s) : postMean (unifCube m) π s ∈ cube m := by
  haveI := unifCube_prob m
  exact postMean_mem (cube m) (convex_Icc _ _) isCompact_Icc (unifCube m) (unifCube_null m) π s hs

lemma mass_bound (m : ℕ) {K : ℕ} (π : Scheme (Fin m → ℝ) K) (T : Finset (Fin K))
    (L R : Fin m → ℝ) (hLR : L ≤ R)
    (hsupp : ∀ s ∈ T, ∀ θ ∈ cube m, π.sig s θ ≠ 0 → θ ∈ Icc L R) :
    ∑ s ∈ T, sigProb (unifCube m) π s ≤ ∏ k, (R k - L k) := by
  haveI := unifCube_prob m
  have hint : ∑ s ∈ T, sigProb (unifCube m) π s = ∫ θ, ∑ s ∈ T, π.sig s θ ∂(unifCube m) := by
    unfold sigProb
    rw [integral_finsetSum]
    intro s _; exact sig_integrable _ π s
  rw [hint]
  have hle : ∫ θ, ∑ s ∈ T, π.sig s θ ∂(unifCube m) ≤
      ∫ θ, (Icc L R).indicator 1 θ ∂(unifCube m) := by
    apply integral_mono_ae
    · exact integrable_finsetSum _ (fun s _ => sig_integrable _ π s)
    · exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    · have hc : ∀ᵐ θ ∂(unifCube m), θ ∈ cube m := ae_restrict_mem measurableSet_Icc
      filter_upwards [hc] with θ hθ
      by_cases h : θ ∈ Icc L R
      · rw [indicator_of_mem h, Pi.one_apply]
        calc ∑ s ∈ T, π.sig s θ ≤ ∑ s, π.sig s θ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun s _ _ => π.sig_nonneg s θ)
          _ = 1 := π.sum_sig θ
      · rw [indicator_of_notMem h]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro s hs
        by_contra hne
        exact h (hsupp s hs θ hθ hne)
  rw [integral_indicator_one measurableSet_Icc] at hle
  refine hle.trans ?_
  rw [← Real.volume_Icc_pi_toReal hLR, measureReal_def]
  exact ENNReal.toReal_mono (by simp [Real.volume_Icc_pi, ENNReal.prod_ne_top])
    (Measure.restrict_apply_le _ _)

lemma mean_strict (m : ℕ) {K : ℕ} (π : Scheme (Fin m → ℝ) K)
    (hπ : IsConvexPartitional (cube m) π) (s : Fin K) (hs : 0 < sigProb (unifCube m) π s)
    (k : Fin m) : 0 < postMean (unifCube m) π s k ∧ postMean (unifCube m) π s k < 1 := by
  have hmem := mean_mem_cube m π s hs
  have h0 : 0 ≤ postMean (unifCube m) π s k := hmem.1 k
  have h1 : postMean (unifCube m) π s k ≤ 1 := hmem.2 k
  have hsupp := convex_part_support m π hπ s hs
  have hsingle : ∑ t ∈ ({s} : Finset (Fin K)), sigProb (unifCube m) π t = sigProb (unifCube m) π s :=
    Finset.sum_singleton _ _
  constructor
  · rcases h0.eq_or_lt with he | hl
    · exfalso
      have hb := mass_bound m π {s} 0 (Function.update 1 k 0)
        (by intro j; by_cases hj : j = k <;> simp [Function.update, hj])
        (by
          intro t ht θ hθ hne
          rw [Finset.mem_singleton] at ht; subst ht
          refine ⟨hθ.1, fun j => ?_⟩
          by_cases hj : j = k
          · subst hj; have := (hsupp θ hθ hne j).1; rw [← he] at this; simpa using this
          · simp [Function.update, hj]; exact hθ.2 j)
      rw [hsingle, Finset.prod_eq_zero (Finset.mem_univ k) (by simp)] at hb
      linarith
    · exact hl
  · rcases h1.eq_or_lt with he | hl
    · exfalso
      have hb := mass_bound m π {s} (Function.update 0 k 1) 1
        (by intro j; by_cases hj : j = k <;> simp [Function.update, hj])
        (by
          intro t ht θ hθ hne
          rw [Finset.mem_singleton] at ht; subst ht
          refine ⟨fun j => ?_, hθ.2⟩
          by_cases hj : j = k
          · subst hj; have := (hsupp θ hθ hne j).2; rw [he] at this; simp at this
            simpa using this
          · simp [Function.update, hj]; exact hθ.1 j)
      rw [hsingle, Finset.prod_eq_zero (Finset.mem_univ k) (by simp)] at hb
      linarith
    · exact hl

lemma cell_mass (m : ℕ) {K : ℕ} (π : Scheme (Fin m → ℝ) K)
    (hπ : IsConvexPartitional (cube m) π) (T : Finset (Fin K)) (τ : Fin m → ℤ)
    (hT : ∀ s ∈ T, 0 < sigProb (unifCube m) π s ∧
      ∀ k, kap (postMean (unifCube m) π s k) = τ k) :
    ∑ s ∈ T, sigProb (unifCube m) π s ≤ ∏ k, (((m : ℝ) + 1) * len (τ k)) := by
  have hM : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hb := mass_bound m π T (fun k => lo ((m : ℝ) + 1) (τ k)) (fun k => hi ((m : ℝ) + 1) (τ k))
    (fun k => lo_le_hi hM (τ k))
    (by
      intro s hs θ hθ hne
      obtain ⟨hp, hk⟩ := hT s hs
      have hsupp := convex_part_support m π hπ s hp θ hθ hne
      refine ⟨fun k => ?_, fun k => ?_⟩
      · obtain ⟨a0, a1⟩ := mean_strict m π hπ s hp k
        have := mem_cell a0 a1 (hθ.1 k) (hθ.2 k) hM (hsupp k).1 (hsupp k).2
        rw [hk k] at this; exact this.1
      · obtain ⟨a0, a1⟩ := mean_strict m π hπ s hp k
        have := mem_cell a0 a1 (hθ.1 k) (hθ.2 k) hM (hsupp k).1 (hsupp k).2
        rw [hk k] at this; exact this.2)
  simpa only [hi_sub_lo] using hb

end F46

namespace F46

lemma final_ineq (N n Kr t U Tt SA SS A3 A2 Mm : ℝ) (hN : 0 ≤ N) (hn : 0 < n) (hKr : 0 < Kr)
    (hTt : 0 ≤ Tt) (hSS : 0 ≤ SS) (hA2 : 0 < A2) (hA3 : 1 < A3) (hMm : 0 < Mm)
    (hU : U ≤ (A3 * Mm) * Tt) (hT : n * Tt ≤ Kr * SA) (hA : SA ≤ t * SS) (ht : 0 ≤ t)
    (harith : A3 * N * t ≤ A2 * (A3 - 1) * n) :
    N / (Kr * A2 * (A3 - 1) * Mm) * U ≤ SS := by
  have hD : 0 < Kr * A2 * (A3 - 1) * Mm := by
    have : 0 < A3 - 1 := by linarith
    positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  have h1 : N * U ≤ N * ((A3 * Mm) * Tt) := mul_le_mul_of_nonneg_left hU hN
  have h2 : n * (N * A3 * Tt) ≤ N * A3 * Kr * t * SS := by
    have := mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hA hKr.le))
      (show 0 ≤ N * A3 by positivity)
    nlinarith
  have h3 : N * A3 * Kr * t * SS ≤ Kr * SS * (A2 * (A3 - 1) * n) := by
    have := mul_le_mul_of_nonneg_left harith (show 0 ≤ Kr * SS by positivity)
    nlinarith
  have h4 : N * A3 * Tt ≤ Kr * SS * (A2 * (A3 - 1)) := by
    have : n * (N * A3 * Tt) ≤ n * (Kr * SS * (A2 * (A3 - 1))) := by nlinarith
    exact le_of_mul_le_mul_left this hn
  have h5 : N * A3 * Tt * Mm ≤ Kr * SS * (A2 * (A3 - 1)) * Mm :=
    mul_le_mul_of_nonneg_right h4 hMm.le
  nlinarith

theorem main (m : ℕ) (hm : 1 ≤ m) (u : (Fin m → ℝ) → ℝ) (hu : IsUtility (cube m) u)
    (K : ℕ) (π : Scheme (Fin m → ℝ) K) (hπ : IsConvexPartitional (cube m) π) :
    ∃ πr : Scheme (Fin m → ℝ) K, IsRectangular πr ∧
      ((K / (1 + 4 ^ m) : ℕ) : ℝ) / ((K : ℝ) * 2 ^ m * (3 ^ m - 1) * ((m : ℝ) + 1) ^ m) *
          expUtil (unifCube m) u π ≤ expUtil (unifCube m) u πr := by
  classical
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; have := π.sum_sig 0; simp at this
    · exact h
  rcases Nat.eq_zero_or_pos (K / (1 + 4 ^ m)) with hN0 | hN0
  · obtain ⟨πr, hr, hle⟩ := rect_scheme_of_boxes m hm u hu K (∅ : Finset ℕ) (fun _ => 0)
      (fun _ => 0) (by simp) (by simp) (by simp) (fun _ => 0) (by simp) (by simp)
      (by simp; exact hK)
    refine ⟨πr, hr, ?_⟩
    rw [hN0]; simpa using hle
  set v : Fin K → ℝ := fun s => sigProb (unifCube m) π s with hv
  set mu : Fin K → Fin m → ℝ := fun s => postMean (unifCube m) π s with hmu
  set w : Fin K → ℝ := fun s => u (mu s) with hw
  set P : Finset (Fin K) := Finset.univ.filter (fun s => 0 < v s) with hP
  set κ : Fin K → Fin m → ℤ := fun s k => kap (mu s k) with hκ
  set C : Finset (Fin m → ℤ) := P.image κ with hC
  have hv0 : ∀ s, 0 ≤ v s := fun s => sigProb_nonneg _ π s
  have hmemP : ∀ s ∈ P, 0 < v s := fun s hs => (Finset.mem_filter.1 hs).2
  have hwI : ∀ s ∈ P, 0 ≤ w s ∧ w s ≤ 1 := fun s hs =>
    hu.mem_Icc _ (mean_mem_cube m π s (hmemP s hs))
  have hstr : ∀ s ∈ P, ∀ k, 0 < mu s k ∧ mu s k < 1 := fun s hs k =>
    mean_strict m π hπ s (hmemP s hs) k
  have hU : expUtil (unifCube m) u π = ∑ s ∈ P, v s * w s := by
    unfold expUtil
    rw [hP, Finset.sum_filter_of_ne]
    intro s _ hne
    rcases (hv0 s).eq_or_lt with h | h
    · exfalso; apply hne; rw [← h]; ring
    · exact h
  have hbest : ∀ τ, ∃ s : Fin K, τ ∈ C →
      (s ∈ P ∧ κ s = τ ∧ ∀ s' ∈ P, κ s' = τ → w s' ≤ w s) := by
    intro τ
    by_cases hτ : τ ∈ C
    · have hne : (P.filter (fun s => κ s = τ)).Nonempty := by
        obtain ⟨s, hs, hsτ⟩ := Finset.mem_image.1 hτ
        exact ⟨s, Finset.mem_filter.2 ⟨hs, hsτ⟩⟩
      obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image _ w hne
      rw [Finset.mem_filter] at hs
      exact ⟨s, fun _ => ⟨hs.1, hs.2, fun s' hs' h' => hmax s' (Finset.mem_filter.2 ⟨hs', h'⟩)⟩⟩
    · exact ⟨⟨0, hK⟩, fun h => absurd h hτ⟩
  choose st hst using hbest
  set a : (Fin m → ℤ) → Fin m → ℝ := fun τ k => mu (st τ) k - dd (mu (st τ) k) / 3 with ha
  set b : (Fin m → ℤ) → Fin m → ℝ := fun τ k => mu (st τ) k + dd (mu (st τ) k) / 3 with hb
  set W : (Fin m → ℤ) → ℝ := fun τ => (∏ k, (b τ k - a τ k)) * u ((1 / 2 : ℝ) • (a τ + b τ))
    with hW
  have hmid : ∀ τ, (1 / 2 : ℝ) • (a τ + b τ) = mu (st τ) := by
    intro τ; funext k; simp only [ha, hb, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hba : ∀ τ k, b τ k - a τ k = 2 * dd (mu (st τ) k) / 3 := by
    intro τ k; simp only [ha, hb]; ring
  have hWeq : ∀ τ, W τ = (∏ k, (2 * dd (mu (st τ) k) / 3)) * w (st τ) := by
    intro τ; simp only [hW, hmid, hba, hw]
  have hW0 : ∀ τ ∈ C, 0 ≤ W τ := by
    intro τ hτ
    obtain ⟨hsP, _, _⟩ := hst τ hτ
    rw [hWeq]
    refine mul_nonneg (Finset.prod_nonneg fun k _ => ?_) (hwI _ hsP).1
    have := dd_pos (hstr _ hsP k).1 (hstr _ hsP k).2
    positivity
  have hcell : ∀ τ ∈ C, ∑ s ∈ P with κ s = τ, v s * w s ≤ (3 * ((m : ℝ) + 1)) ^ m * W τ := by
    intro τ hτ
    obtain ⟨hsP, hsκ, hsmax⟩ := hst τ hτ
    have hmass := cell_mass m π hπ (P.filter (fun s => κ s = τ)) τ (by
      intro s hs
      rw [Finset.mem_filter] at hs
      exact ⟨hmemP s hs.1, fun k => congrFun hs.2 k⟩)
    have hprod : ∏ k, (((m : ℝ) + 1) * len (τ k)) ≤
        (3 * ((m : ℝ) + 1)) ^ m * ∏ k, (2 * dd (mu (st τ) k) / 3) := by
      have e : (3 * ((m : ℝ) + 1)) ^ m * ∏ k, (2 * dd (mu (st τ) k) / 3) =
          ∏ k : Fin m, ((3 * ((m : ℝ) + 1)) * (2 * dd (mu (st τ) k) / 3)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [e]
      apply Finset.prod_le_prod
      · intro k _; have := len_pos (τ k); positivity
      · intro k _
        have hk : τ k = kap (mu (st τ) k) := (congrFun hsκ k).symm
        have := len_le_two_dd (hstr _ hsP k).1 (hstr _ hsP k).2
        rw [hk]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
        nlinarith
    calc ∑ s ∈ P with κ s = τ, v s * w s ≤ ∑ s ∈ P with κ s = τ, v s * w (st τ) := by
          apply Finset.sum_le_sum
          intro s hs
          rw [Finset.mem_filter] at hs
          exact mul_le_mul_of_nonneg_left (hsmax s hs.1 hs.2) (hv0 s)
      _ = (∑ s ∈ P with κ s = τ, v s) * w (st τ) := by rw [Finset.sum_mul]
      _ ≤ ((3 * ((m : ℝ) + 1)) ^ m * ∏ k, (2 * dd (mu (st τ) k) / 3)) * w (st τ) :=
          mul_le_mul_of_nonneg_right (hmass.trans hprod) (hwI _ hsP).1
      _ = (3 * ((m : ℝ) + 1)) ^ m * W τ := by rw [hWeq]; ring
  have htotal : expUtil (unifCube m) u π ≤ (3 * ((m : ℝ) + 1)) ^ m * ∑ τ ∈ C, W τ := by
    rw [hU, ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := C)
      (fun s hs => Finset.mem_image_of_mem κ hs), Finset.mul_sum]
    exact Finset.sum_le_sum hcell
  set n := K / (2 * m + 1) with hn
  have hCK : C.card ≤ K := by
    calc C.card ≤ P.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
      _ = K := by simp
  have hTt0 : 0 ≤ ∑ τ ∈ C, W τ := Finset.sum_nonneg hW0
  have hnK : n ≤ K := Nat.div_le_self _ _
  obtain ⟨A, hAC, hAn, hAsum⟩ : ∃ A ⊆ C, A.card ≤ n ∧
      (n : ℝ) * ∑ τ ∈ C, W τ ≤ K * ∑ τ ∈ A, W τ := by
    by_cases hnC : n ≤ C.card
    · obtain ⟨A, hAC, hAc, hA⟩ := topn W C hW0 n hnC
      refine ⟨A, hAC, hAc.le, hA.trans ?_⟩
      have : 0 ≤ ∑ τ ∈ A, W τ := Finset.sum_nonneg fun τ hτ => hW0 τ (hAC hτ)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCK) this
    · refine ⟨C, subset_rfl, by omega, ?_⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnK) hTt0
  set par : (Fin m → ℤ) → (Fin m → Bool) := fun τ k => decide (τ k % 2 = 0) with hpar
  obtain ⟨q, hq⟩ := pigeon A par W (fun τ hτ => hW0 τ (hAC hτ))
  set S := A.filter (fun τ => par τ = q) with hS
  set t := (A.image par).card with ht
  have htn : t ≤ n := (Finset.card_image_le).trans hAn
  have ht2 : t ≤ 2 ^ m := by
    calc t ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ _
      _ = 2 ^ m := by simp
  have hSC : S ⊆ C := (Finset.filter_subset _ _).trans hAC
  have hSn : S.card ≤ n := (Finset.card_filter_le _ _).trans hAn
  have hpe : ∀ τ ∈ S, ∀ k, (τ k % 2 = 0 ↔ q k = true) := by
    intro τ hτ k
    rw [hS, Finset.mem_filter] at hτ
    have := congrFun hτ.2 k
    simp only [hpar] at this
    rw [← this]; simp
  have hcellS : ∀ τ ∈ S, ∀ k, τ k = kap (mu (st τ) k) := by
    intro τ hτ k
    exact (congrFun (hst τ (hSC hτ)).2.1 k).symm
  obtain ⟨πr, hr, hle⟩ := rect_scheme_of_boxes m hm u hu K S a b
    (by
      intro τ hτ k
      obtain ⟨h0, h1⟩ := hstr _ (hst τ (hSC hτ)).1 k
      have := dd_le_left (mu (st τ) k)
      have := dd_pos h0 h1
      simp only [ha, Pi.zero_apply]; linarith)
    (by
      intro τ hτ k
      obtain ⟨h0, h1⟩ := hstr _ (hst τ (hSC hτ)).1 k
      have := dd_pos h0 h1
      simp only [ha, hb]; linarith)
    (by
      intro τ hτ k
      obtain ⟨h0, h1⟩ := hstr _ (hst τ (hSC hτ)).1 k
      have := dd_le_right (mu (st τ) k)
      have := dd_pos h0 h1
      simp only [hb, Pi.one_apply]; linarith)
    (fun τ k => τ k / 2)
    (by
      intro τ hτ τ' hτ' hg
      funext k
      have h1 := hpe τ hτ k
      have h2 := hpe τ' hτ' k
      have h3 := congrFun hg k
      simp only at h3
      by_cases hq : q k = true
      · have e1 := h1.2 hq; have e2 := h2.2 hq; omega
      · have e1 : ¬ τ k % 2 = 0 := fun h => hq (h1.1 h)
        have e2 : ¬ τ' k % 2 = 0 := fun h => hq (h2.1 h)
        omega)
    (by
      intro τ hτ τ' hτ' k hlt
      have h1 := hpe τ hτ k
      have h2 := hpe τ' hτ' k
      have h2k : τ k + 2 ≤ τ' k := by
        by_cases hq : q k = true
        · have e1 := h1.2 hq; have e2 := h2.2 hq; omega
        · have e1 : ¬ τ k % 2 = 0 := fun h => hq (h1.1 h)
          have e2 : ¬ τ' k % 2 = 0 := fun h => hq (h2.1 h)
          omega
      rw [hcellS τ hτ k, hcellS τ' hτ' k] at h2k
      obtain ⟨a0, a1⟩ := hstr _ (hst τ (hSC hτ)).1 k
      obtain ⟨b0, b1⟩ := hstr _ (hst τ' (hSC hτ')).1 k
      have := sep a0 a1 b0 b1 h2k
      simp only [ha, hb]; linarith)
    (by
      have : (2 * m + 1) * S.card ≤ K :=
        (Nat.mul_le_mul_left _ hSn).trans (by rw [hn, mul_comm]; exact Nat.div_mul_le_self K _)
      exact max_le hK this)
  refine ⟨πr, hr, ?_⟩
  have hSS : ∑ τ ∈ S, W τ ≤ expUtil (unifCube m) u πr := hle
  have hSS0 : 0 ≤ ∑ τ ∈ S, W τ := Finset.sum_nonneg fun τ hτ => hW0 τ (hSC hτ)
  have har := arith m hm K t htn ht2
  rw [← hn] at har
  have harR : (3 : ℝ) ^ m * ((K / (1 + 4 ^ m) : ℕ) : ℝ) * t ≤ 2 ^ m * (3 ^ m - 1) * n := by
    have : ((3 ^ m * (K / (1 + 4 ^ m)) * t + 2 ^ m * n : ℕ) : ℝ) ≤ ((2 ^ m * 3 ^ m * n : ℕ) : ℝ) :=
      by exact_mod_cast har
    push_cast at this
    linarith
  have hNn : 0 < n := by
    have h4 : 2 * m + 1 ≤ 1 + 4 ^ m := by have := two_mul_le_four_pow m; omega
    have : K / (1 + 4 ^ m) ≤ K / (2 * m + 1) := Nat.div_le_div_left h4 (by omega)
    omega
  have hA3 : (1 : ℝ) < 3 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  refine (final_ineq _ (n : ℝ) (K : ℝ) (t : ℝ) _ _ _ _ ((3 : ℝ) ^ m) ((2 : ℝ) ^ m)
    (((m : ℝ) + 1) ^ m) (by positivity) (by exact_mod_cast hNn) (by exact_mod_cast hK)
    hTt0 hSS0 (by positivity) hA3 (by positivity) (by rw [← mul_pow]; exact htotal) hAsum hq
    (by positivity) harR).trans hSS

end F46

theorem solution (m : ℕ) (hm : 1 ≤ m) (u : (Fin m → ℝ) → ℝ) (hu : IsUtility (cube m) u)
    (K : ℕ) (π : Scheme (Fin m → ℝ) K) (hπ : IsConvexPartitional (cube m) π) :
    ∃ πr : Scheme (Fin m → ℝ) K, IsRectangular πr ∧
      ((K / (1 + 4 ^ m) : ℕ) : ℝ) / ((K : ℝ) * 2 ^ m * (3 ^ m - 1) * ((m : ℝ) + 1) ^ m) *
          expUtil (unifCube m) u π ≤ expUtil (unifCube m) u πr :=
  F46.main m hm u hu K π hπ
