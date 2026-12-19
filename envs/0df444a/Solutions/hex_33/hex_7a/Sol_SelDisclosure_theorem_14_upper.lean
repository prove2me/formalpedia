-- Prove2me | solution 1 for SelDisclosure.theorem_14_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:39:16.10021+00:00
-- url     : https://prove2.me/submissions/2dd5c9b8-8df0-4d13-8be4-a19174b8f027

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
import Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame
import Theorems.hex_f1.hex_ba.Thm_SelDisclosure_finite_separation
import Theorems.hex_21.hex_7a.Thm_SelDisclosure_finite_concentration
import Theorems.hex_1a.hex_83.Thm_SelDisclosure_finite_typeMass
import Theorems.hex_46.hex_28.Thm_SelDisclosure_limitGame_interval
import Theorems.hex_32.hex_b0.Thm_SelDisclosure_theorem_4_v2
import Theorems.hex_4a.hex_18.Thm_SelDisclosure_outcome_continuous_v2
import Theorems.hex_37.hex_46.Thm_SelDisclosure_theorem_14_upper_interior
import Theorems.hex_70.hex_93.Thm_SelDisclosure_finTL_reward
import Theorems.hex_7f.hex_8f.Thm_MethodOfTypes_multinomial_prob_lower

open MeasureTheory ProbabilityTheory Filter Topology

namespace UPT
open SelDisclosure

set_option linter.unusedSectionVars false

variable {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

/-! ### Finite-game helpers -/

lemma finWeight_nonneg (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGN : IsDataCountLaw N GN)
    (c : D → ℕ) (j : Fin J) : 0 ≤ finWeight G GN c j := by
  unfold finWeight
  have := hGN.1 (∑ d, c d)
  have := G.prior_nonneg j
  have : 0 ≤ ∏ d, G.f j d ^ c d := Finset.prod_nonneg fun d _ => pow_nonneg (G.f_nonneg j d) _
  positivity

lemma zero_of_weight (G : Game J D) (GN : ℕ → ℝ) {c : D → ℕ} {k : Fin J}
    (h : finWeight G GN c k ≠ 0) (d : D) (hf : G.f k d = 0) : c d = 0 := by
  by_contra hc
  apply h
  unfold finWeight
  rw [Finset.prod_eq_zero (Finset.mem_univ d) (by rw [hf]; exact zero_pow hc), mul_zero]

lemma mem_iff {N : ℕ} (hN : 1 ≤ N) (s c : D → ℕ) :
    (∀ d, (c d : ℝ) / N ≤ (s d : ℝ) / N) ↔ c ≤ s := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  constructor
  · intro h d
    have := h d
    rw [div_le_div_iff_of_pos_right hN'] at this
    exact_mod_cast this
  · intro h d
    rw [div_le_div_iff_of_pos_right hN']
    exact_mod_cast h d

lemma bdd (G : Game J D) (N : ℕ) (β : (D → ℕ) → Fin J → ℝ) (x : D → ℝ) :
    BddAbove (postMean G β '' {c | c ∈ countTypes D N ∧ ∀ d, (c d : ℝ) / N ≤ x d}) := by
  apply Set.Finite.bddAbove
  apply Set.Finite.image
  exact (countTypes D N).finite_toSet.subset fun c hc => hc.1

lemma fto_le_finOutcome (G : Game J D) (N : ℕ) (β : (D → ℕ) → Fin J → ℝ) {c : D → ℕ}
    (hc : c ∈ countTypes D N) {x : D → ℝ} (hx : ∀ d, (c d : ℝ) / N ≤ x d) :
    finTypeOutcome G N β c ≤ finOutcome G N β x := by
  unfold finTypeOutcome finOutcome
  refine csSup_le_csSup (bdd G N β x) ⟨postMean G β c, c, ⟨hc, fun d => le_rfl⟩, rfl⟩ ?_
  apply Set.image_mono
  rintro m ⟨hm, hmd⟩
  exact ⟨hm, fun d => (hmd d).trans (hx d)⟩

lemma fto_mono (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (β : (D → ℕ) → Fin J → ℝ) {c c' : D → ℕ}
    (hc' : c' ∈ countTypes D N) (h : c' ≤ c) :
    finTypeOutcome G N β c' ≤ finTypeOutcome G N β c :=
  fto_le_finOutcome G N β hc' ((mem_iff hN c c').mpr h)

lemma sum_le_N {N : ℕ} {c : D → ℕ} (hc : c ∈ countTypes D N) : ∑ d, c d ≤ N :=
  (Finset.mem_filter.mp hc).2

/-- Mass of the types whose size satisfies `Q`. -/
lemma mass_count (G : Game J D) (N : ℕ) (GN : ℕ → ℝ) (k : Fin J) (Q : ℕ → Prop)
    [DecidablePred Q] :
    ∑ c ∈ (countTypes D N).filter (fun c => Q (∑ d, c d)), finWeight G GN c k =
      G.prior k * ∑ n ∈ (Finset.range (N + 1)).filter Q, GN n := by
  rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : D → ℕ => ∑ d, c d)
    (t := (Finset.range (N + 1)).filter Q)]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [← finite_typeMass G N GN k n (by omega), Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hc, -, h⟩; exact ⟨hc, h⟩
    · rintro ⟨hc, h⟩; exact ⟨hc, h ▸ hn.2, h⟩
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨?_, hc.2⟩
    have := sum_le_N hc.1
    rw [Finset.mem_range]; omega

/-- The empirical mass of the data fractions in `(a, b]`. -/
noncomputable def H (GN : ℕ → ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => a < (n : ℝ) / N ∧ (n : ℝ) / N ≤ b), GN n

/-- Atypical types for the state `k`. -/
def Atyp (G : Game J D) (N : ℕ) (δ : ℝ) (k : Fin J) (c : D → ℕ) : Prop :=
  ∃ d, δ * N ≤ |(c d : ℝ) - (∑ d', c d' : ℕ) * G.f k d|

open Classical in
lemma conc' (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGN : IsDataCountLaw N GN)
    (k : Fin J) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ c ∈ (countTypes D N).filter (fun c => Atyp G N δ k c), finWeight G GN c k ≤
      2 * Fintype.card D * G.prior k * Real.exp (-(δ ^ 2 * N / 4)) := by
  have h := finite_concentration G N GN hGN k δ hδ0 hδ1
  convert h using 2
  ext c; simp [Atyp]

open Classical in
lemma mass_bounds (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGN : IsDataCountLaw N GN)
    (k : Fin J) {δ ρ p q : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (P : Finset (D → ℕ)) (hPsub : P ⊆ countTypes D N)
    (hout : ∀ c ∈ P, ¬ Atyp G N δ k c → (∀ d, G.f k d = 0 → c d = 0) →
        p - 2 * ρ < ((∑ d, c d : ℕ) : ℝ) / N ∧ ((∑ d, c d : ℕ) : ℝ) / N ≤ q + ρ)
    (hin : ∀ c ∈ countTypes D N, ¬ Atyp G N δ k c → (∀ d, G.f k d = 0 → c d = 0) →
        p + ρ < ((∑ d, c d : ℕ) : ℝ) / N → ((∑ d, c d : ℕ) : ℝ) / N ≤ q - 2 * ρ → c ∈ P) :
    ∑ c ∈ P, finWeight G GN c k ≤ G.prior k * H GN N (p - 2 * ρ) (q + ρ) +
        2 * Fintype.card D * G.prior k * Real.exp (-(δ ^ 2 * N / 4)) ∧
    G.prior k * H GN N (p + ρ) (q - 2 * ρ) -
        2 * Fintype.card D * G.prior k * Real.exp (-(δ ^ 2 * N / 4)) ≤
      ∑ c ∈ P, finWeight G GN c k := by
  have hconc := conc' G hGN k hδ0 hδ1
  have hw := fun c j => finWeight_nonneg G hGN c j
  constructor
  · set Q : ℕ → Prop := fun n => p - 2 * ρ < (n : ℝ) / N ∧ (n : ℝ) / N ≤ q + ρ
    have hm := mass_count G N GN k Q
    calc ∑ c ∈ P, finWeight G GN c k
        ≤ ∑ c ∈ P, ((if Q (∑ d, c d) then finWeight G GN c k else 0) +
            (if Atyp G N δ k c then finWeight G GN c k else 0)) := by
          apply Finset.sum_le_sum
          intro c hc
          by_cases h0 : finWeight G GN c k = 0
          · rw [h0]; split_ifs <;> simp
          by_cases ha : Atyp G N δ k c
          · rw [if_pos ha]; split_ifs <;> linarith [hw c k]
          · rw [if_pos (hout c hc ha (zero_of_weight G GN h0))]; split_ifs <;> linarith [hw c k]
      _ ≤ ∑ c ∈ countTypes D N, ((if Q (∑ d, c d) then finWeight G GN c k else 0) +
            (if Atyp G N δ k c then finWeight G GN c k else 0)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hPsub
          intro c _ _
          split_ifs <;> linarith [hw c k]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hm]
          exact add_le_add le_rfl hconc
  · set Q : ℕ → Prop := fun n => p + ρ < (n : ℝ) / N ∧ (n : ℝ) / N ≤ q - 2 * ρ
    have hm := mass_count G N GN k Q
    have key : ∑ c ∈ countTypes D N, (if Q (∑ d, c d) then finWeight G GN c k else 0) ≤
        ∑ c ∈ countTypes D N, ((if c ∈ P then finWeight G GN c k else 0) +
            (if Atyp G N δ k c then finWeight G GN c k else 0)) := by
      apply Finset.sum_le_sum
      intro c hc
      by_cases h0 : finWeight G GN c k = 0
      · rw [h0]; split_ifs <;> simp
      by_cases ha : Atyp G N δ k c
      · rw [if_pos ha]; split_ifs <;> linarith [hw c k]
      · by_cases hQ : Q (∑ d, c d)
        · rw [if_pos hQ, if_pos (hin c hc ha (zero_of_weight G GN h0) hQ.1 hQ.2)]
          split_ifs <;> linarith [hw c k]
        · rw [if_neg hQ]; split_ifs <;> linarith [hw c k]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
      hm, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hPsub] at key
    have e : G.prior k * H GN N (p + ρ) (q - 2 * ρ) =
        G.prior k * ∑ n ∈ (Finset.range (N + 1)).filter Q, GN n := rfl
    have hc2 : ∑ c ∈ (countTypes D N).filter (fun c => Atyp G N δ k c), finWeight G GN c k ≤
        2 * Fintype.card D * G.prior k * Real.exp (-(δ ^ 2 * N / 4)) := hconc
    linarith

/-! ### Typical types -/

lemma typ_up (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (k : Fin J) (c : D → ℕ) {δ ρ : ℝ}
    (hδρ : ∀ d, 0 < G.f k d → δ ≤ ρ * G.f k d)
    (htyp : ¬ Atyp G N δ k c) (hzero : ∀ d, G.f k d = 0 → c d = 0) (d : D) :
    (c d : ℝ) / N ≤ (((∑ d', c d' : ℕ) : ℝ) / N + ρ) * G.f k d := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  unfold Atyp at htyp
  push Not at htyp
  rcases (G.f_nonneg k d).lt_or_eq with hf | hf
  · rw [div_le_iff₀ hN']
    have h1 := (abs_lt.mp (htyp d)).2
    have h2 := hδρ d hf
    have : δ * N ≤ ρ * G.f k d * N := mul_le_mul_of_nonneg_right h2 hN'.le
    have e : (((∑ d', c d' : ℕ) : ℝ) / N + ρ) * G.f k d * N =
        ((∑ d', c d' : ℕ) : ℝ) * G.f k d + ρ * G.f k d * N := by
      field_simp
    rw [e]; linarith
  · rw [hzero d hf.symm, ← hf]; simp

lemma typ_down (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (k : Fin J) (c : D → ℕ) {δ ρ μ' : ℝ}
    (hδρ : ∀ d, 0 < G.f k d → δ ≤ ρ * G.f k d)
    (htyp : ¬ Atyp G N δ k c) (hμ' : μ' ≤ ((∑ d', c d' : ℕ) : ℝ) / N - ρ) (d : D) :
    (N : ℝ) * (μ' * G.f k d) ≤ c d := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  unfold Atyp at htyp
  push Not at htyp
  rcases (G.f_nonneg k d).lt_or_eq with hf | hf
  · have h1 := (abs_lt.mp (htyp d)).1
    have h2 := hδρ d hf
    have : δ * N ≤ ρ * G.f k d * N := mul_le_mul_of_nonneg_right h2 hN'.le
    have h3 : (N : ℝ) * (μ' * G.f k d) ≤ N * ((((∑ d', c d' : ℕ) : ℝ) / N - ρ) * G.f k d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ' hf.le) hN'.le
    have e : (N : ℝ) * ((((∑ d', c d' : ℕ) : ℝ) / N - ρ) * G.f k d) =
        ((∑ d', c d' : ℕ) : ℝ) * G.f k d - ρ * G.f k d * N := by
      field_simp
    linarith
  · rw [← hf]; simp

/-! ### Thresholds along rays -/

lemma upper_mono (G : Game J D) (M : Set (D → ℝ)) {μ μ₀ : ℝ} {j : Fin J}
    (h : (μ, j) ∈ upperSet G M) (hle : μ ≤ μ₀) (h1 : μ₀ ≤ 1) : (μ₀, j) ∈ upperSet G M := by
  obtain ⟨hμ, m, hm, h0, hma⟩ := h
  exact ⟨⟨hμ.1.trans hle, h1⟩, m, hm, h0,
    fun d => (hma d).trans (mul_le_mul_of_nonneg_right hle (G.f_nonneg _ _))⟩

noncomputable def thr (U : Set (ℝ × Fin J)) (k : Fin J) : ℝ := sInf ({μ | (μ, k) ∈ U} ∪ {2})

lemma lb (G : Game J D) (M : Set (D → ℝ)) (k : Fin J) :
    ∀ μ ∈ ({μ | (μ, k) ∈ upperSet G M} ∪ {2} : Set ℝ), 0 ≤ μ := by
  rintro μ (h | h)
  · exact h.1.1
  · rw [Set.mem_singleton_iff.mp h]; norm_num

lemma thr_nonneg (G : Game J D) (M : Set (D → ℝ)) (k : Fin J) : 0 ≤ thr (upperSet G M) k :=
  le_csInf ⟨2, Or.inr rfl⟩ (lb G M k)

lemma thr_le (G : Game J D) (M : Set (D → ℝ)) {k : Fin J} {μ : ℝ}
    (h : (μ, k) ∈ upperSet G M) : thr (upperSet G M) k ≤ μ :=
  csInf_le ⟨0, lb G M k⟩ (Or.inl h)

lemma mem_of_thr_lt (G : Game J D) (M : Set (D → ℝ)) {k : Fin J} {μ : ℝ} (h1 : μ ≤ 1)
    (h : thr (upperSet G M) k < μ) : (μ, k) ∈ upperSet G M := by
  obtain ⟨s, hs, hsμ⟩ := exists_lt_of_csInf_lt
    (show ({μ | (μ, k) ∈ upperSet G M} ∪ {2} : Set ℝ).Nonempty from ⟨2, Or.inr rfl⟩) h
  rcases hs with hs | hs
  · exact upper_mono G M hs hsμ.le h1
  · rw [Set.mem_singleton_iff.mp hs] at hsμ; linarith

/-! ### Empirical vs continuum interval masses -/

noncomputable def Gc (G : Game J D) (j : Fin J) (x : ℝ) : ℝ := ∫ t in Set.Iic x, G.g j t

lemma Gc_sub (G : Game J D) (j : Fin J) (x y : ℝ) :
    Gc G j y - Gc G j x = ∫ t in x..y, G.g j t :=
  intervalIntegral.integral_Iic_sub_Iic (G.g_integrable j).integrableOn
    (G.g_integrable j).integrableOn

lemma Gc_lip (G : Game J D) (j : Fin J) {M : ℝ} (hM : ∀ x, G.g j x ≤ M) {x y : ℝ}
    (hxy : x ≤ y) : 0 ≤ Gc G j y - Gc G j x ∧ Gc G j y - Gc G j x ≤ M * (y - x) := by
  rw [Gc_sub]
  constructor
  · exact intervalIntegral.integral_nonneg hxy fun t _ => G.g_nonneg j t
  · calc ∫ t in x..y, G.g j t ≤ ∫ t in x..y, M :=
          intervalIntegral.integral_mono_on hxy (G.g_integrable j).intervalIntegrable
            intervalIntegrable_const fun t _ => hM t
      _ = M * (y - x) := by simp; ring

lemma H_nonneg (GN : ℕ → ℝ) (hGN0 : ∀ n, 0 ≤ GN n) (N : ℕ) (a b : ℝ) : 0 ≤ H GN N a b :=
  Finset.sum_nonneg fun n _ => hGN0 n

lemma H_empty (GN : ℕ → ℝ) (N : ℕ) {a b : ℝ} (h : b < a) : H GN N a b = 0 :=
  Finset.sum_eq_zero fun n hn => by
    rw [Finset.mem_filter] at hn
    exact absurd (hn.2.1.trans_le hn.2.2) (not_lt.mpr h.le)

lemma H_bounds (G : Game J D) (k : Fin J) {Mg : ℝ} (hMg0 : 0 ≤ Mg) (hMg : ∀ x, G.g k x ≤ Mg)
    (GN : ℕ → ℝ) (hGN0 : ∀ n, 0 ≤ GN n) (N : ℕ) {γ ρ p q : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ)
    (hint : ∀ a b : ℝ, a ≤ b → |H GN N a b - ∫ x in a..b, G.g k x| < γ) :
    H GN N (p - 2 * ρ) (q + ρ) ≤ (∫ x in p..max p q, G.g k x) + 3 * ρ * Mg + γ ∧
    (∫ x in p..max p q, G.g k x) - 3 * ρ * Mg - γ ≤ H GN N (p + ρ) (q - 2 * ρ) := by
  have lip := fun x y (h : x ≤ y) => Gc_lip G k hMg h
  have hI : ∫ x in p..max p q, G.g k x = Gc G k (max p q) - Gc G k p := (Gc_sub G k _ _).symm
  constructor
  · by_cases h : p - 2 * ρ ≤ q + ρ
    · have h1 := (abs_lt.mp (hint _ _ h)).2
      rw [← Gc_sub] at h1
      have h2 := lip (q + ρ) (max p q + ρ) (by linarith [le_max_right p q])
      have h3 := lip (max p q) (max p q + ρ) (by linarith)
      have h4 := lip (p - 2 * ρ) p (by linarith)
      rw [hI]
      have e3 : Mg * (max p q + ρ - max p q) = ρ * Mg := by ring
      have e4 : Mg * (p - (p - 2 * ρ)) = 2 * ρ * Mg := by ring
      linarith [h2.1, h3.2, h4.2]
    · rw [H_empty _ _ (by linarith)]
      have := (lip p (max p q) (le_max_left p q)).1
      rw [hI]
      have : 0 ≤ ρ * Mg := mul_nonneg hρ.le hMg0
      linarith
  · by_cases h : p + ρ ≤ q - 2 * ρ
    · have h1 := (abs_lt.mp (hint _ _ h)).1
      rw [← Gc_sub] at h1
      have hm : max p q = q := max_eq_right (by linarith)
      have h2 := lip (q - 2 * ρ) q (by linarith)
      have h4 := lip p (p + ρ) (by linarith)
      rw [hI, hm]
      have e2 : Mg * (q - (q - 2 * ρ)) = 2 * ρ * Mg := by ring
      have e4 : Mg * (p + ρ - p) = ρ * Mg := by ring
      linarith [h2.2, h4.2]
    · have h0 := H_nonneg GN hGN0 N (p + ρ) (q - 2 * ρ)
      have h2 := (lip p (max p q) (le_max_left p q)).2
      have h3 : max p q - p ≤ 3 * ρ := by
        rcases le_total p q with hpq | hpq
        · rw [max_eq_right hpq]; linarith
        · rw [max_eq_left hpq]; linarith
      have : Mg * (max p q - p) ≤ Mg * (3 * ρ) := mul_le_mul_of_nonneg_left h3 hMg0
      rw [hI]
      linarith

/-! ### The finite pool versus the continuum thresholds -/

/-- Messages of `𝒢_N` that earn at least `v`, as datasets. -/
def Mpp (G : Game J D) (N : ℕ) (β : (D → ℕ) → Fin J → ℝ) (v : ℝ) : Set (D → ℝ) :=
  {y | ∃ c ∈ countTypes D N, v ≤ finTypeOutcome G N β c ∧ y = fun d => (c d : ℝ) / N}

/-- Count vectors dominating `N x` for some `x ∈ F`. -/
def Mfin (F : Set (D → ℝ)) (N : ℕ) : Set (D → ℕ) := {m | ∃ x ∈ F, ∀ d, (N : ℝ) * x d ≤ m d}

lemma frac_le_one {N : ℕ} (hN : 1 ≤ N) {c : D → ℕ} (hc : c ∈ countTypes D N) :
    ((∑ d, c d : ℕ) : ℝ) / N ≤ 1 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_le_one hN']
  exact_mod_cast sum_le_N hc

lemma P_out (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (β : (D → ℕ) → Fin J → ℝ) (k : Fin J)
    {δ ρ v : ℝ} (hρ : 0 < ρ) (hδρ : ∀ d, 0 < G.f k d → δ ≤ ρ * G.f k d)
    (F : Set (D → ℝ)) (hF : ∀ x ∈ F, 0 ≤ x)
    {c : D → ℕ} (hc : c ∈ countTypes D N)
    (hcv : finTypeOutcome G N β c < v) (hcm : ∃ m ∈ Mfin F N, m ≤ c)
    (htyp : ¬ Atyp G N δ k c) (hzero : ∀ d, G.f k d = 0 → c d = 0) :
    min (thr (upperSet G F) k) 1 - 2 * ρ < ((∑ d, c d : ℕ) : ℝ) / N ∧
      ((∑ d, c d : ℕ) : ℝ) / N ≤ min (thr (upperSet G (Mpp G N β v)) k) 1 + ρ := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set μ := ((∑ d, c d : ℕ) : ℝ) / N with hμ
  have hμ1 : μ ≤ 1 := frac_le_one hN hc
  have hμ0 : 0 ≤ μ := by positivity
  constructor
  · by_cases h : μ + ρ ≤ 1
    · obtain ⟨m, ⟨x, hx, hxm⟩, hmc⟩ := hcm
      have hmem : (μ + ρ, k) ∈ upperSet G F := by
        refine ⟨⟨by linarith, h⟩, x, hx, hF x hx, fun d => ?_⟩
        have h1 : x d ≤ (c d : ℝ) / N := by
          rw [le_div_iff₀ hN']
          have : (m d : ℝ) ≤ c d := by exact_mod_cast hmc d
          linarith [hxm d]
        exact h1.trans (typ_up G hN k c hδρ htyp hzero d)
      have := thr_le G F hmem
      have := min_le_left (thr (upperSet G F) k) 1
      linarith
    · have := min_le_right (thr (upperSet G F) k) 1
      linarith
  · rw [← min_add_add_right]
    refine le_min ?_ (by linarith)
    by_contra hlt
    push Not at hlt
    have hmem := mem_of_thr_lt G (Mpp G N β v) (k := k) (μ := μ - ρ) (by linarith) (by linarith)
    obtain ⟨-, y, ⟨c', hc', hvc', rfl⟩, -, hy⟩ := hmem
    have hle : c' ≤ c := by
      intro d
      have h1 := hy d
      have h2 := typ_down G hN k c hδρ htyp (μ' := μ - ρ) le_rfl d
      simp only [dataset] at h1
      have h3 : (c' d : ℝ) ≤ c d := by
        rw [div_le_iff₀ hN'] at h1
        linarith
      exact_mod_cast h3
    have := fto_mono G hN β hc' hle
    linarith

lemma P_in (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (β : (D → ℕ) → Fin J → ℝ) (k : Fin J)
    {δ ρ v : ℝ} (hρ : 0 < ρ) (hδρ : ∀ d, 0 < G.f k d → δ ≤ ρ * G.f k d)
    (F : Set (D → ℝ))
    {c : D → ℕ} (hc : c ∈ countTypes D N)
    (htyp : ¬ Atyp G N δ k c) (hzero : ∀ d, G.f k d = 0 → c d = 0)
    (h1 : min (thr (upperSet G F) k) 1 + ρ < ((∑ d, c d : ℕ) : ℝ) / N)
    (h2 : ((∑ d, c d : ℕ) : ℝ) / N ≤ min (thr (upperSet G (Mpp G N β v)) k) 1 - 2 * ρ) :
    finTypeOutcome G N β c < v ∧ ∃ m ∈ Mfin F N, m ≤ c := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set μ := ((∑ d, c d : ℕ) : ℝ) / N with hμ
  have hμ1 : μ ≤ 1 := frac_le_one hN hc
  have hμ0 : 0 ≤ μ := by positivity
  constructor
  · by_contra hv
    push Not at hv
    have hmem : (μ + ρ, k) ∈ upperSet G (Mpp G N β v) := by
      have := min_le_right (thr (upperSet G (Mpp G N β v)) k) 1
      refine ⟨⟨by linarith, by linarith⟩, fun d => (c d : ℝ) / N, ⟨c, hc, hv, rfl⟩,
        fun d => by positivity, fun d => ?_⟩
      exact typ_up G hN k c hδρ htyp hzero d
    have := thr_le G _ hmem
    have := min_le_left (thr (upperSet G (Mpp G N β v)) k) 1
    linarith
  · have ha : thr (upperSet G F) k < μ - ρ := by
      by_contra h
      push Not at h
      have : μ - ρ ≤ min (thr (upperSet G F) k) 1 := le_min h (by linarith)
      linarith
    obtain ⟨-, x, hx, -, hxle⟩ := mem_of_thr_lt G F (k := k) (μ := μ - ρ) (by linarith) ha
    refine ⟨c, ⟨x, hx, fun d => ?_⟩, le_rfl⟩
    have h3 := hxle d
    simp only [dataset] at h3
    have h4 := typ_down G hN k c hδρ htyp (μ' := μ - ρ) le_rfl d
    have : (N : ℝ) * x d ≤ N * ((μ - ρ) * G.f k d) := mul_le_mul_of_nonneg_left h3 hN'.le
    linarith

lemma S_in (G : Game J D) (M1 M2 : Set (D → ℝ)) (k : Fin J) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0:ℝ) 1)
    (h1 : min (thr (upperSet G M1) k) 1 < μ)
    (h2 : μ < max (min (thr (upperSet G M1) k) 1) (min (thr (upperSet G M2) k) 1)) :
    (μ, k) ∈ upperSet G M1 \ upperSet G M2 := by
  have hq : μ < min (thr (upperSet G M2) k) 1 := by
    rcases lt_max_iff.mp h2 with h | h
    · linarith
    · exact h
  have ha : thr (upperSet G M1) k < μ := by
    by_contra h
    push Not at h
    have : μ ≤ min (thr (upperSet G M1) k) 1 := le_min h hμ.2
    linarith
  refine ⟨mem_of_thr_lt G M1 hμ.2 ha, fun hm => ?_⟩
  have := thr_le G M2 hm
  have := min_le_left (thr (upperSet G M2) k) 1
  linarith

lemma S_out (G : Game J D) (M1 M2 : Set (D → ℝ)) (k : Fin J) {μ : ℝ}
    (h : (μ, k) ∈ upperSet G M1 \ upperSet G M2) :
    min (thr (upperSet G M1) k) 1 ≤ μ ∧
      μ ≤ max (min (thr (upperSet G M1) k) 1) (min (thr (upperSet G M2) k) 1) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨(min_le_left _ _).trans (thr_le G M1 h1), ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  refine le_min ?_ h1.1.2
  by_contra hlt
  push Not at hlt
  exact h2 (mem_of_thr_lt G M2 h1.1.2 hlt)

/-! ### Type-law computations (as in the proof of `outcome_continuous_v2`) -/

lemma typeLaw_apply (G : Game J D) (P : Set (ℝ × Fin J)) :
    typeLaw G P = ∑ k, ENNReal.ofReal (G.prior k) *
      ∫⁻ x in (fun y : ℝ => (y, k)) ⁻¹' P, ENNReal.ofReal (G.g k x) := by
  unfold typeLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, (measurableEmbedding_prod_mk_right k).map_apply,
    withDensity_apply']

lemma typeLaw_slice (G : Game J D) (P : Set (ℝ × Fin J)) (l : Fin J) :
    typeLaw G (P ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l) *
      ∫⁻ x in (fun y : ℝ => (y, l)) ⁻¹' P, ENNReal.ofReal (G.g l x) := by
  rw [typeLaw_apply, Finset.sum_eq_single l]
  · congr 2
    ext x; simp
  · intro k _ hk
    have : (fun y : ℝ => (y, k)) ⁻¹' (P ∩ {t | t.2 = l}) = ∅ := by
      ext x; simp [hk]
    rw [this]; simp
  · simp

lemma typeLaw_sum (G : Game J D) (P : Set (ℝ × Fin J)) :
    typeLaw G P = ∑ l, typeLaw G (P ∩ {t | t.2 = l}) := by
  rw [typeLaw_apply]
  exact Finset.sum_congr rfl fun l _ => (typeLaw_slice G P l).symm

lemma lint_interval (G : Game J D) (l : Fin J) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) (s : Set ℝ)
    (h1 : Set.Ioo x₁ x₂ ∩ Set.Icc 0 1 ⊆ s) (h2 : s ⊆ Set.Icc x₁ x₂) :
    ∫⁻ x in s, ENNReal.ofReal (G.g l x) = ENNReal.ofReal (∫ x in x₁..x₂, G.g l x) := by
  have hind : (fun x => ENNReal.ofReal (G.g l x)) =
      (Set.Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (G.g l x)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · simp [hx]
    · simp [hx, G.g_support l x hx]
  have key : ∫⁻ x in Set.Ioo x₁ x₂, ENNReal.ofReal (G.g l x) =
      ENNReal.ofReal (∫ x in x₁..x₂, G.g l x) := by
    rw [intervalIntegral.integral_of_le h, ofReal_integral_eq_lintegral_ofReal
      (G.g_integrable l).integrableOn (Filter.Eventually.of_forall fun x => G.g_nonneg l x),
      setLIntegral_congr Ioo_ae_eq_Ioc]
  apply le_antisymm
  · calc ∫⁻ x in s, ENNReal.ofReal (G.g l x) ≤ ∫⁻ x in Set.Icc x₁ x₂, ENNReal.ofReal (G.g l x) :=
          lintegral_mono_set h2
      _ = _ := by rw [← setLIntegral_congr Ioo_ae_eq_Icc, key]
  · calc ENNReal.ofReal (∫ x in x₁..x₂, G.g l x)
          = ∫⁻ x in Set.Ioo x₁ x₂ ∩ Set.Icc 0 1, ENNReal.ofReal (G.g l x) := by
            rw [← key, hind, setLIntegral_indicator measurableSet_Icc, Set.inter_comm]
            rw [← hind]
      _ ≤ _ := lintegral_mono_set h1

lemma slice_mass (G : Game J D) (P : Set (ℝ × Fin J)) (l : Fin J) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂)
    (hin : ∀ μ ∈ Set.Icc (0:ℝ) 1, x₁ < μ → μ < x₂ → (μ, l) ∈ P)
    (hout : ∀ μ, (μ, l) ∈ P → x₁ ≤ μ ∧ μ ≤ x₂) :
    typeLaw G (P ∩ {t | t.2 = l}) =
      ENNReal.ofReal (G.prior l * ∫ x in x₁..x₂, G.g l x) := by
  rw [typeLaw_slice, lint_interval G l h]
  · rw [ENNReal.ofReal_mul (G.prior_nonneg l)]
  · rintro μ ⟨hμ, hI⟩
    exact hin μ hI hμ.1 hμ.2
  · intro μ hμ
    exact hout μ hμ

lemma pool_formula (G : Game J D) (P : Set (ℝ × Fin J)) (I : Fin J → ℝ)
    (hI0 : ∀ l, 0 ≤ I l)
    (hI : ∀ l, typeLaw G (P ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * I l)) :
    poolValue G P = (∑ l, G.θ l * (G.prior l * I l)) / ∑ l, G.prior l * I l := by
  unfold poolValue
  rw [typeLaw_sum G P]
  simp_rw [hI]
  rw [ENNReal.toReal_sum (fun l _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (G.prior_nonneg _) (hI0 _))]

lemma typeLaw_pos_iff_sum (G : Game J D) (P : Set (ℝ × Fin J)) (I : Fin J → ℝ)
    (hI : ∀ l, typeLaw G (P ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * I l))
    (hpos : 0 < ∑ l, G.prior l * I l) (hI0 : ∀ l, 0 ≤ I l) : 0 < typeLaw G P := by
  rw [typeLaw_sum G P]
  simp_rw [hI]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (G.prior_nonneg _) (hI0 _))]
  exact ENNReal.ofReal_pos.mpr hpos

/-! ### Constants -/

lemma gbound (G : Game J D) (hG : MainTextData G) : ∃ M, 0 ≤ M ∧ ∀ k x, G.g k x ≤ M := by
  obtain ⟨g, hgk, hgc, -, -⟩ := hG
  obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image hgc : BddAbove (g '' Set.Icc 0 1))
  refine ⟨max M 0, le_max_right _ _, fun k x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0:ℝ) 1
  · rw [hgk k]; exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [G.g_support k x hx]; exact le_max_right _ _

lemma fmin (G : Game J D) : ∃ φ > 0, ∀ k d, 0 < G.f k d → φ ≤ G.f k d := by
  classical
  let s := (Finset.univ : Finset (Fin J × D)).filter (fun p => 0 < G.f p.1 p.2)
  by_cases hs : s.Nonempty
  · obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun p => G.f p.1 p.2) hs
    exact ⟨G.f p.1 p.2, (Finset.mem_filter.mp hp).2, fun k d hkd =>
      hmin (k, d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkd⟩)⟩
  · exact ⟨1, one_pos, fun k d hkd =>
      absurd ⟨(k, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkd⟩⟩ hs⟩

lemma prior_le_one (G : Game J D) (k : Fin J) : G.prior k ≤ 1 := by
  rw [← G.prior_sum]
  exact Finset.single_le_sum (fun j _ => G.prior_nonneg j) (Finset.mem_univ k)


/-! ### Upper-pool geometry -/

lemma U_out (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (β : (D → ℕ) → Fin J → ℝ) (k : Fin J)
    {δ ρ v : ℝ} (hρ : 0 < ρ) (hδρ : ∀ d, 0 < G.f k d → δ ≤ ρ * G.f k d)
    (F : Set (D → ℝ))
    {c : D → ℕ} (hc : c ∈ countTypes D N)
    (hcv : v ≤ finTypeOutcome G N β c) (hcm : ¬ ∃ m ∈ Mfin F N, m ≤ c)
    (htyp : ¬ Atyp G N δ k c) (hzero : ∀ d, G.f k d = 0 → c d = 0) :
    min (thr (upperSet G (Mpp G N β v)) k) 1 - 2 * ρ < ((∑ d, c d : ℕ) : ℝ) / N ∧
      ((∑ d, c d : ℕ) : ℝ) / N ≤ min (thr (upperSet G F) k) 1 + ρ := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set μ := ((∑ d, c d : ℕ) : ℝ) / N with hμ
  have hμ1 : μ ≤ 1 := frac_le_one hN hc
  have hμ0 : 0 ≤ μ := by positivity
  constructor
  · by_cases h : μ + ρ ≤ 1
    · have hmem : (μ + ρ, k) ∈ upperSet G (Mpp G N β v) :=
        ⟨⟨by linarith, h⟩, fun d => (c d : ℝ) / N, ⟨c, hc, hcv, rfl⟩,
          fun d => by positivity, fun d => typ_up G hN k c hδρ htyp hzero d⟩
      have := thr_le G _ hmem
      have := min_le_left (thr (upperSet G (Mpp G N β v)) k) 1
      linarith
    · have := min_le_right (thr (upperSet G (Mpp G N β v)) k) 1
      linarith
  · rw [← min_add_add_right]
    refine le_min ?_ (by linarith)
    by_contra hlt
    push Not at hlt
    obtain ⟨-, x, hx, -, hxle⟩ :=
      mem_of_thr_lt G F (k := k) (μ := μ - ρ) (by linarith) (by linarith)
    apply hcm
    refine ⟨c, ⟨x, hx, fun d => ?_⟩, le_rfl⟩
    have h3 := hxle d
    simp only [dataset] at h3
    have h4 := typ_down G hN k c hδρ htyp (μ' := μ - ρ) le_rfl d
    have : (N : ℝ) * x d ≤ N * ((μ - ρ) * G.f k d) := mul_le_mul_of_nonneg_left h3 hN'.le
    linarith

lemma U_in (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (β : (D → ℕ) → Fin J → ℝ) (k : Fin J)
    {δ ρ v : ℝ} (hρ : 0 < ρ) (hδρ : ∀ d, 0 < G.f k d → δ ≤ ρ * G.f k d)
    (F : Set (D → ℝ)) (hF : ∀ x ∈ F, 0 ≤ x)
    {c : D → ℕ} (hc : c ∈ countTypes D N)
    (htyp : ¬ Atyp G N δ k c) (hzero : ∀ d, G.f k d = 0 → c d = 0)
    (h1 : min (thr (upperSet G (Mpp G N β v)) k) 1 + ρ < ((∑ d, c d : ℕ) : ℝ) / N)
    (h2 : ((∑ d, c d : ℕ) : ℝ) / N ≤ min (thr (upperSet G F) k) 1 - 2 * ρ) :
    v ≤ finTypeOutcome G N β c ∧ ¬ ∃ m ∈ Mfin F N, m ≤ c := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set μ := ((∑ d, c d : ℕ) : ℝ) / N with hμ
  have hμ1 : μ ≤ 1 := frac_le_one hN hc
  have hμ0 : 0 ≤ μ := by positivity
  constructor
  · have ha : thr (upperSet G (Mpp G N β v)) k < μ - ρ := by
      by_contra h
      push Not at h
      have : μ - ρ ≤ min (thr (upperSet G (Mpp G N β v)) k) 1 := le_min h (by linarith)
      linarith
    obtain ⟨-, y, ⟨c', hc', hvc', rfl⟩, -, hy⟩ :=
      mem_of_thr_lt G (Mpp G N β v) (k := k) (μ := μ - ρ) (by linarith) ha
    have hle : c' ≤ c := by
      intro d
      have h1 := hy d
      have h2 := typ_down G hN k c hδρ htyp (μ' := μ - ρ) le_rfl d
      simp only [dataset] at h1
      have h3 : (c' d : ℝ) ≤ c d := by
        rw [div_le_iff₀ hN'] at h1
        linarith
      exact_mod_cast h3
    exact hvc'.trans (fto_mono G hN β hc' hle)
  · rintro ⟨m, ⟨x, hx, hxm⟩, hmc⟩
    have hq1 := min_le_right (thr (upperSet G F) k) 1
    have hmem : (μ + ρ, k) ∈ upperSet G F := by
      refine ⟨⟨by linarith, by linarith⟩, x, hx, hF x hx, fun d => ?_⟩
      have h1 : x d ≤ (c d : ℝ) / N := by
        rw [le_div_iff₀ hN']
        have : (m d : ℝ) ≤ c d := by exact_mod_cast hmc d
        linarith [hxm d]
      exact h1.trans (typ_up G hN k c hδρ htyp hzero d)
    have := thr_le G F hmem
    have := min_le_left (thr (upperSet G F) k) 1
    linarith

/-! ### Continuum monotonicity -/

lemma topPay {G : Game J D} {σ : Kernel (ℝ × Fin J) (D → ℝ)} {β : (D → ℝ) → Fin J → ℝ}
    (h : IsImitationEq_v2 G σ β) (v : ℝ) (t : ℝ × Fin J)
    (ht : t.1 ∈ Set.Icc (0 : ℝ) 1) :
    t ∈ upperSet G (frontier_v2 G β v) ↔ v ≤ outcomeAt G β (dataset G t) := by
  have := h.1.1
  have best (s : ℝ × Fin J) (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) :
      IsGreatest (postMean G β '' {m | CanSend (dataset G s) m})
        (outcomeAt G β (dataset G s)) := by
    obtain ⟨m,hm,hmax⟩ := (show ∀ᵐ m ∂σ s, CanSend (dataset G s) m ∧
      ∀ m', CanSend (dataset G s) m' → postMean G β m' ≤ postMean G β m
        from h.1.2.2.2 s hs).exists
    have ha : IsGreatest (postMean G β '' {m | CanSend (dataset G s) m}) (postMean G β m) := by
      refine ⟨⟨m, hm, rfl⟩, ?_⟩
      rintro _ ⟨m',hm',rfl⟩
      exact hmax _ hm'
    unfold outcomeAt
    rw [ha.csSup_eq]
    exact ha
  constructor
  · rintro ⟨_, _, ⟨k, x, hx, hv, rfl⟩, _, hle⟩
    obtain ⟨m, hm, he⟩ := (best (x,k) hx).1
    apply hv.trans
    exact (best _ ht).2 ⟨m, ⟨hm.1,hm.2.trans hle⟩,he⟩
  · intro hv
    exact ⟨ht, _, ⟨t.2,t.1,ht,hv,rfl⟩, fun d => mul_nonneg ht.1 (G.f_nonneg _ d), le_rfl⟩

lemma zero_mem (N : ℕ) : (0 : D → ℕ) ∈ countTypes D N := by
  simp [countTypes, Fintype.mem_piFinset]

lemma pm_le_fto (G : Game J D) (N : ℕ) (β : (D → ℕ) → Fin J → ℝ) {c : D → ℕ}
    (hc : c ∈ countTypes D N) : postMean G β c ≤ finTypeOutcome G N β c := by
  unfold finTypeOutcome finOutcome
  exact le_csSup (bdd G N β _) ⟨c, ⟨hc, fun d => le_rfl⟩, rfl⟩


lemma uhat_le_of_canSend {G : Game J D} {σ : Kernel (ℝ × Fin J) (D → ℝ)} {β : (D → ℝ) → Fin J → ℝ}
    (hσ : IsImitationEq_v2 G σ β) {s t : ℝ × Fin J}
    (hs : s.1 ∈ Set.Icc (0:ℝ) 1) (ht : t.1 ∈ Set.Icc (0:ℝ) 1)
    (hst : CanSend (dataset G t) (dataset G s)) :
    outcomeAt G β (dataset G s) ≤ outcomeAt G β (dataset G t) := by
  have h1 := (topPay hσ (outcomeAt G β (dataset G s)) s hs).mpr le_rfl
  obtain ⟨_, m, hm, h0, hle⟩ := h1
  exact (topPay hσ _ t ht).mp ⟨ht, m, hm, h0, hle.trans hst.2⟩

lemma uhat_mono {G : Game J D} {σ : Kernel (ℝ × Fin J) (D → ℝ)} {β : (D → ℝ) → Fin J → ℝ}
    (hσ : IsImitationEq_v2 G σ β) (k : Fin J) {μ μ' : ℝ} (h0 : 0 ≤ μ)
    (hle : μ ≤ μ') (h1 : μ' ≤ 1) : uhat G β k μ ≤ uhat G β k μ' := by
  apply uhat_le_of_canSend hσ (s := (μ, k)) (t := (μ', k)) ⟨h0, hle.trans h1⟩ ⟨h0.trans hle, h1⟩
  exact ⟨fun d => mul_nonneg h0 (G.f_nonneg k d),
    fun d => mul_le_mul_of_nonneg_right hle (G.f_nonneg k d)⟩

lemma finOutcome_mono (G : Game J D) (N : ℕ) (β : (D → ℕ) → Fin J → ℝ) (j : Fin J)
    {μ μ' : ℝ} (h0 : 0 ≤ μ) (hle : μ ≤ μ') :
    finOutcome G N β (dataset G (μ, j)) ≤ finOutcome G N β (dataset G (μ', j)) := by
  unfold finOutcome
  apply csSup_le_csSup (bdd G N β _)
  · refine ⟨_, ⟨0, ⟨zero_mem N, fun d => ?_⟩, rfl⟩⟩
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div, dataset]
    exact mul_nonneg h0 (G.f_nonneg j d)
  · apply Set.image_mono
    rintro c ⟨hc, hcd⟩
    refine ⟨hc, fun d => (hcd d).trans ?_⟩
    simp only [dataset]
    exact mul_le_mul_of_nonneg_right hle (G.f_nonneg j d)

lemma mem_of_le {N : ℕ} {m c : D → ℕ} (hc : c ∈ countTypes D N) (h : m ≤ c) :
    m ∈ countTypes D N := by
  unfold countTypes at *
  rw [Finset.mem_filter, Fintype.mem_piFinset] at *
  refine ⟨fun d => ?_, (Finset.sum_le_sum fun d _ => h d).trans hc.2⟩
  have := hc.1 d
  rw [Finset.mem_range] at *
  exact lt_of_le_of_lt (h d) this

/-! ### The full-data type earns at least its state -/

lemma theta_le_top (G : Game J D) (hG : MainTextData G) (hreg : Regular G)
    {σ : Kernel (ℝ × Fin J) (D → ℝ)} {β : (D → ℝ) → Fin J → ℝ}
    (hσ : IsImitationEq_v2 G σ β) (j0 : Fin J) : G.θ j0 ≤ uhat G β j0 1 := by
  classical
  by_contra hlt
  push Not at hlt
  set w := uhat G β j0 1 with hw
  set v0 := (w + G.θ j0) / 2 with hv0
  -- every other state has an outcome where it is less likely than `j0`
  have hsep : ∀ l, l ≠ j0 → ∃ d, G.f l d < G.f j0 d := by
    intro l hl
    by_contra h
    push Not at h
    have heq : G.f l = G.f j0 := by
      have := (Finset.sum_eq_sum_iff_of_le (fun d _ => h d)).mp (by rw [G.f_sum, G.f_sum])
      funext d; exact (this d (Finset.mem_univ d)).symm
    exact hl (hreg.2.1 heq)
  choose dl hdl using hsep
  have hev : ∀ᶠ lam in 𝓝[<] (1:ℝ), 0 < lam ∧ ∀ l (hl : l ≠ j0), G.f l (dl l hl) < lam * G.f j0 (dl l hl) := by
    refine (Filter.eventually_of_mem (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)) (fun _ h => h.1)).and ?_
    rw [eventually_all]
    intro l
    by_cases hl : l = j0
    · exact Eventually.of_forall fun _ h => absurd hl h
    · have h1 := hdl l hl
      have hpos : 0 < G.f j0 (dl l hl) := lt_of_le_of_lt (G.f_nonneg l _) h1
      have hr : G.f l (dl l hl) / G.f j0 (dl l hl) < 1 := (div_lt_one hpos).mpr h1
      filter_upwards [Ioo_mem_nhdsLT hr] with lam hlam hl'
      have := hlam.1
      rw [div_lt_iff₀ hpos] at this
      linarith
  obtain ⟨lam, ⟨hlam0, hlaml⟩, hlam1⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨d0, hd0⟩ := (show ∃ d, 0 < G.f j0 d by
    by_contra h
    push Not at h
    have : ∑ d, G.f j0 d ≤ 0 := Finset.sum_nonpos fun d _ => h d
    rw [G.f_sum] at this; linarith)
  set T := upperSet G {dataset G (lam, j0)} \ upperSet G (frontier_v2 G β v0) with hT
  have hmemT : ∀ μ, (μ, j0) ∈ T ↔ μ ∈ Set.Icc lam 1 := by
    intro μ
    constructor
    · rintro ⟨⟨hμ, m, hm, -, hle⟩, -⟩
      rw [Set.mem_singleton_iff] at hm
      subst hm
      have := hle d0
      simp only [dataset] at this
      exact ⟨le_of_mul_le_mul_right this hd0, hμ.2⟩
    · rintro ⟨h1, h2⟩
      have hμ : μ ∈ Set.Icc (0:ℝ) 1 := ⟨hlam0.le.trans h1, h2⟩
      refine ⟨⟨hμ, _, rfl, fun d => mul_nonneg hlam0.le (G.f_nonneg _ _),
        fun d => mul_le_mul_of_nonneg_right h1 (G.f_nonneg _ _)⟩, fun h => ?_⟩
      have := (topPay hσ v0 (μ, j0) hμ).mp h
      have h3 : outcomeAt G β (dataset G (μ, j0)) ≤ w := uhat_mono hσ j0 hμ.1 h2 le_rfl
      linarith
  have hnotT : ∀ μ l, l ≠ j0 → (μ, l) ∉ T := by
    rintro μ l hl ⟨⟨hμ, m, hm, -, hle⟩, -⟩
    rw [Set.mem_singleton_iff] at hm
    subst hm
    have h1 := hle (dl l hl)
    simp only [dataset] at h1
    have h2 : μ * G.f l (dl l hl) ≤ G.f l (dl l hl) := mul_le_of_le_one_left (G.f_nonneg _ _) hμ.2
    linarith [hlaml l hl]
  let I : Fin J → ℝ := fun l => if l = j0 then ∫ x in lam..1, G.g l x else 0
  have hI0 : ∀ l, 0 ≤ I l := by
    intro l; simp only [I]; split_ifs
    · exact intervalIntegral.integral_nonneg hlam1.le fun x _ => G.g_nonneg l x
    · exact le_rfl
  have hslice : ∀ l, typeLaw G (T ∩ {t | t.2 = l}) = ENNReal.ofReal (G.prior l * I l) := by
    intro l
    by_cases hl : l = j0
    · subst hl
      simp only [I, if_pos rfl]
      exact slice_mass G T l hlam1.le (fun μ hμ h1 h2 => (hmemT μ).mpr ⟨h1.le, h2.le⟩)
        (fun μ h => (hmemT μ).mp h)
    · simp only [I, if_neg hl]
      have := slice_mass G T l (le_refl (0:ℝ)) (fun μ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
        (fun μ h => absurd h (hnotT μ l hl))
      rw [this]; simp
  have hint : 0 < ∫ x in lam..1, G.g j0 x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (G.g_integrable j0).intervalIntegrable
      (fun x hx => hreg.2.2 j0 x ⟨hlam0.trans hx.1, hx.2⟩) hlam1
  have hsum : ∑ l, G.prior l * I l = G.prior j0 * ∫ x in lam..1, G.g j0 x := by
    rw [Finset.sum_eq_single j0]
    · simp [I]
    · intro l _ hl; simp [I, hl]
    · simp
  have hsumθ : ∑ l, G.θ l * (G.prior l * I l) = G.θ j0 * (G.prior j0 * ∫ x in lam..1, G.g j0 x) := by
    rw [Finset.sum_eq_single j0]
    · simp [I]
    · intro l _ hl; simp [I, hl]
    · simp
  have hpos : 0 < ∑ l, G.prior l * I l := by rw [hsum]; exact mul_pos (hreg.1 j0) hint
  have h4 := (theorem_4_v2 G hG hreg σ β hσ v0 {dataset G (lam, j0)}).2
    (typeLaw_pos_iff_sum G T I hslice hpos hI0)
  rw [pool_formula G T I hI0 hslice, hsumθ, hsum, mul_div_assoc, div_self (ne_of_gt
    (mul_pos (hreg.1 j0) hint)), mul_one] at h4
  linarith

/-! ### The largest mass of `f_k` inside `f_{j₀}` -/

noncomputable def nu (f fk : D → ℝ) : ℝ := sSup {μ : ℝ | μ ∈ Set.Icc (0:ℝ) 1 ∧ ∀ d, μ * fk d ≤ f d}

lemma nu_bdd (f fk : D → ℝ) : BddAbove {μ : ℝ | μ ∈ Set.Icc (0:ℝ) 1 ∧ ∀ d, μ * fk d ≤ f d} :=
  ⟨1, fun _ h => h.1.2⟩

lemma nu_ne (f fk : D → ℝ) (hf : ∀ d, 0 ≤ f d) :
    ({μ : ℝ | μ ∈ Set.Icc (0:ℝ) 1 ∧ ∀ d, μ * fk d ≤ f d}).Nonempty :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, fun d => by simp [hf d]⟩

lemma le_nu (f fk : D → ℝ) {μ : ℝ} (hμ : μ ∈ Set.Icc (0:ℝ) 1) (h : ∀ d, μ * fk d ≤ f d) :
    μ ≤ nu f fk :=
  le_csSup (nu_bdd f fk) ⟨hμ, h⟩

lemma nu_mem (f fk : D → ℝ) (hf : ∀ d, 0 ≤ f d) (hk : ∀ d, 0 ≤ fk d) :
    nu f fk ∈ Set.Icc (0:ℝ) 1 ∧ ∀ d, nu f fk * fk d ≤ f d := by
  refine ⟨⟨le_csSup (nu_bdd f fk) ⟨⟨le_rfl, zero_le_one⟩, fun d => by simp [hf d]⟩,
    csSup_le (nu_ne f fk hf) fun _ h => h.1.2⟩, fun d => ?_⟩
  rcases (hk d).lt_or_eq with h | h
  · have : nu f fk ≤ f d / fk d :=
      csSup_le (nu_ne f fk hf) fun μ hμ => (le_div_iff₀ h).mpr (hμ.2 d)
    exact (le_div_iff₀ h).mp this
  · rw [← h, mul_zero]; exact hf d

lemma nu_lt_one (G : Game J D) (hreg : Regular G) {j0 k : Fin J} (hk : k ≠ j0) :
    nu (G.f j0) (G.f k) < 1 := by
  obtain ⟨⟨_, h1⟩, h2⟩ := nu_mem (G.f j0) (G.f k) (G.f_nonneg j0) (G.f_nonneg k)
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [h] at h2
    simp only [one_mul] at h2
    have := (Finset.sum_eq_sum_iff_of_le (fun d _ => h2 d)).mp (by rw [G.f_sum, G.f_sum])
    exact hk (hreg.2.1 (funext fun d => this d (Finset.mem_univ d)))


/-! ### Discrete intermediate values -/

lemma ivt : ∀ (k : ℕ) (a b : D → ℕ), a ≤ b → ∀ n, ∑ d, a d + k = n → n ≤ ∑ d, b d →
    ∃ c, a ≤ c ∧ c ≤ b ∧ ∑ d, c d = n := by
  intro k
  induction k with
  | zero => intro a b hab n hn _; exact ⟨a, le_rfl, hab, by omega⟩
  | succ k ih =>
    intro a b hab n hn hnb
    obtain ⟨d0, hd0⟩ : ∃ d, a d < b d := by
      by_contra h
      push Not at h
      have : ∑ d, b d ≤ ∑ d, a d := Finset.sum_le_sum fun d _ => h d
      omega
    set a' : D → ℕ := a + Pi.single d0 1 with ha'
    have hab' : a' ≤ b := by
      intro d
      by_cases h : d = d0
      · subst h; simp [a']; omega
      · simp [a', h]; exact hab d
    have hsum : ∑ d, a' d = ∑ d, a d + 1 := by
      simp only [a', Pi.add_apply]
      rw [Finset.sum_add_distrib, Finset.sum_pi_single']
      simp
    obtain ⟨c, h1, h2, h3⟩ := ih a' b hab' n (by omega) hnb
    refine ⟨c, fun d => le_trans ?_ (h1 d), h2, h3⟩
    simp [a']

lemma f_le_one (G : Game J D) (k : Fin J) (d : D) : G.f k d ≤ 1 := by
  rw [← G.f_sum k]
  exact Finset.single_le_sum (fun d _ => G.f_nonneg k d) (Finset.mem_univ d)

/-! ### Likelihood ratios near the full sample -/

lemma ratio (p q : D → ℝ) (hp0 : ∀ d, 0 ≤ p d) (hp1 : ∑ d, p d = 1) (hq0 : ∀ d, 0 ≤ q d)
    (hq1 : ∑ d, q d = 1) (hne : p ≠ q) :
    ∃ κ > 0, ∃ L > 0, ∀ N : ℕ, 1 ≤ N → ∀ c : D → ℕ, (∀ d, (c d : ℝ) ≤ N * p d) →
      (∀ d, N * p d - κ * N ≤ c d) → ∏ d, q d ^ c d ≤ Real.exp (-(L * N)) * ∏ d, p d ^ c d := by
  have hprodp : ∀ c : D → ℕ, 0 ≤ ∏ d, p d ^ c d :=
    fun c => Finset.prod_nonneg fun d _ => pow_nonneg (hp0 d) _
  by_cases hA : ∃ d, 0 < p d ∧ q d = 0
  · obtain ⟨d, hpd, hqd⟩ := hA
    refine ⟨p d / 2, by positivity, 1, one_pos, fun N hN c _ hlo => ?_⟩
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have h1 := hlo d
    have hcd : c d ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at h1
      have : 0 < (N:ℝ) * p d - p d / 2 * N := by nlinarith
      linarith
    rw [Finset.prod_eq_zero (Finset.mem_univ d) (by rw [hqd]; exact zero_pow hcd)]
    exact mul_nonneg (Real.exp_pos _).le (hprodp c)
  push Not at hA
  have hqpos : ∀ d, 0 < p d → 0 < q d := fun d h => lt_of_le_of_ne (hq0 d) (hA d h).symm
  set ℓ : D → ℝ := fun d => if 0 < p d then Real.log (q d / p d) else 0 with hℓ
  set Lm := ∑ d, p d * ℓ d with hLm
  set Λ := ∑ d, |ℓ d| with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun d _ => abs_nonneg _
  have hLneg : Lm < 0 := by
    have hle : ∀ d ∈ Finset.univ, p d * ℓ d ≤ q d - p d := by
      intro d _
      simp only [hℓ]
      split_ifs with h
      · have h1 := Real.log_le_sub_one_of_pos (div_pos (hqpos d h) h)
        have h2 := mul_le_mul_of_nonneg_left h1 h.le
        have e : p d * (q d / p d - 1) = q d - p d := by field_simp
        linarith
      · have : p d = 0 := le_antisymm (not_lt.mp h) (hp0 d)
        rw [this]; simp [hq0 d]
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hne
    have hlt : p d * ℓ d < q d - p d := by
      simp only [hℓ]
      split_ifs with h
      · have hne1 : q d / p d ≠ 1 := by
          intro h1; rw [div_eq_one_iff_eq h.ne'] at h1; exact hd h1.symm
        have h1 := Real.log_lt_sub_one_of_pos (div_pos (hqpos d h) h) hne1
        have h2 := mul_lt_mul_of_pos_left h1 h
        have e : p d * (q d / p d - 1) = q d - p d := by field_simp
        linarith
      · have h0 : p d = 0 := le_antisymm (not_lt.mp h) (hp0 d)
        rw [h0] at hd ⊢
        have : 0 < q d := lt_of_le_of_ne (hq0 d) hd
        simp; exact this
    have := Finset.sum_lt_sum hle ⟨d, Finset.mem_univ d, hlt⟩
    rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at this
    exact this
  refine ⟨-Lm / (2 * (Λ + 1)), by
    apply div_pos (by linarith); positivity, -Lm / 2, by linarith, fun N _ c hup hlo => ?_⟩
  have hfac : ∀ d, q d ^ c d = p d ^ c d * Real.exp (c d * ℓ d) := by
    intro d
    simp only [hℓ]
    split_ifs with h
    · rw [mul_comm (c d : ℝ), ← Real.rpow_def_of_pos (div_pos (hqpos d h) h), Real.rpow_natCast,
        ← mul_pow, mul_div_cancel₀ _ h.ne']
    · have h0 : p d = 0 := le_antisymm (not_lt.mp h) (hp0 d)
      have : (c d : ℝ) ≤ 0 := by have := hup d; rw [h0, mul_zero] at this; exact this
      have hc0 : c d = 0 := by exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      simp [hc0]
  have hprod : ∏ d, q d ^ c d = (∏ d, p d ^ c d) * Real.exp (∑ d, c d * ℓ d) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun d _ => hfac d
  have hdev : ∀ d, |(c d : ℝ) - N * p d| ≤ -Lm / (2 * (Λ + 1)) * N := by
    intro d
    rw [abs_le]
    constructor
    · have := hlo d; linarith
    · have := hup d
      have : 0 ≤ -Lm / (2 * (Λ + 1)) * N := by
        apply mul_nonneg (div_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg _)
      linarith
  have hS : ∑ d, (c d : ℝ) * ℓ d ≤ -(-Lm / 2 * N) := by
    have e : ∑ d, (c d : ℝ) * ℓ d = N * Lm + ∑ d, ((c d : ℝ) - N * p d) * ℓ d := by
      rw [hLm, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    have h2 : ∑ d, ((c d : ℝ) - N * p d) * ℓ d ≤
        ∑ d, -Lm / (2 * (Λ + 1)) * N * |ℓ d| := by
      apply Finset.sum_le_sum
      intro d _
      calc ((c d : ℝ) - N * p d) * ℓ d ≤ |((c d : ℝ) - N * p d) * ℓ d| := le_abs_self _
        _ = |(c d : ℝ) - N * p d| * |ℓ d| := abs_mul _ _
        _ ≤ -Lm / (2 * (Λ + 1)) * N * |ℓ d| :=
          mul_le_mul_of_nonneg_right (hdev d) (abs_nonneg _)
    rw [← Finset.mul_sum] at h2
    have h3 : -Lm / (2 * (Λ + 1)) * N * Λ ≤ -Lm / 2 * N := by
      have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
      have h4 : -Lm / (2 * (Λ + 1)) * Λ ≤ -Lm / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    rw [e]
    linarith
  rw [hprod, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hS) (hprodp c)

/-! ### Polynomial against exponential -/

lemma poly_exp (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ((N:ℝ) + 1) ^ m * Real.exp (-(a * N))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => a * ((N:ℝ) + 1)) atTop atTop := by
    apply Tendsto.const_mul_atTop ha
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp h1).const_mul
    ((a ^ m)⁻¹ * Real.exp a)
  rw [mul_zero] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp]
  rw [mul_pow, show -(a * ((N:ℝ) + 1)) = -(a * N) + -a by ring, Real.exp_add]
  have : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have ha' : a ^ m ≠ 0 := pow_ne_zero _ ha.ne'
  calc (a ^ m)⁻¹ * Real.exp a * (a ^ m * ((N:ℝ) + 1) ^ m * (Real.exp (-(a * N)) * Real.exp (-a)))
      = ((a ^ m)⁻¹ * a ^ m) * (Real.exp a * Real.exp (-a)) *
          (((N:ℝ) + 1) ^ m * Real.exp (-(a * N))) := by ring
    _ = ((N:ℝ) + 1) ^ m * Real.exp (-(a * N)) := by rw [inv_mul_cancel₀ ha', this]; ring


/-! ### Exclusion of typical types of other states -/

lemma excl (G : Game J D) {N : ℕ} (hN : 1 ≤ N) (β : (D → ℕ) → Fin J → ℝ) {j0 k : Fin J}
    {δ ρ φ v a : ℝ} (hρ : 0 < ρ) (hδρ : ∀ d, 0 < G.f k d → δ ≤ ρ * G.f k d)
    (hφ : ∀ d, 0 < G.f j0 d → φ ≤ G.f j0 d) (h4ρ : 4 * ρ ≤ φ)
    (hA : 0 < nu (G.f j0) (G.f k) → nu (G.f j0) (G.f k) + 2 * ρ ≤ a ∧
        finOutcome G N β (dataset G (a, k)) < v)
    (hB : finOutcome G N β (dataset G (1/2, j0)) < v)
    {c : D → ℕ} (hc : c ∈ countTypes D N) (hcx : ∀ d, (c d : ℝ) ≤ N * G.f j0 d)
    (htyp : ¬ Atyp G N δ k c) (hzero : ∀ d, G.f k d = 0 → c d = 0) :
    finTypeOutcome G N β c < v := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set μ := ((∑ d, c d : ℕ) : ℝ) / N with hμ
  have hμ1 : μ ≤ 1 := frac_le_one hN hc
  have hμ0 : 0 ≤ μ := by positivity
  obtain ⟨⟨hnu0, hnu1⟩, -⟩ := nu_mem (G.f j0) (G.f k) (G.f_nonneg j0) (G.f_nonneg k)
  have hμν : μ ≤ nu (G.f j0) (G.f k) + ρ := by
    by_contra h
    push Not at h
    have hle := le_nu (G.f j0) (G.f k) (μ := μ - ρ) ⟨by linarith, by linarith⟩ (fun d => by
      have h1 := typ_down G hN k c hδρ htyp (μ' := μ - ρ) le_rfl d
      have h3 : (N:ℝ) * ((μ - ρ) * G.f k d) ≤ N * G.f j0 d := h1.trans (hcx d)
      exact le_of_mul_le_mul_left h3 hN')
    linarith
  have hup := typ_up G hN k c hδρ htyp hzero
  rcases hnu0.lt_or_eq with hpos | hz
  · obtain ⟨ha, hfin⟩ := hA hpos
    refine lt_of_le_of_lt (fto_le_finOutcome G N β hc fun d => ?_) hfin
    simp only [dataset]
    exact (hup d).trans (mul_le_mul_of_nonneg_right (by linarith) (G.f_nonneg k d))
  · refine lt_of_le_of_lt (fto_le_finOutcome G N β hc fun d => ?_) hB
    simp only [dataset]
    rcases (G.f_nonneg j0 d).lt_or_eq with hp | hp
    · have h1 := hup d
      have h2 := f_le_one G k d
      have h3 := hφ d hp
      have h5 : μ + ρ ≤ 2 * ρ := by linarith
      have : (μ + ρ) * G.f k d ≤ 2 * ρ := by nlinarith [G.f_nonneg k d]
      linarith
    · have := hcx d
      rw [← hp, mul_zero] at this
      have h0 : (c d : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      rw [h0, ← hp]; simp

lemma lo_of_sum {N : ℕ} {f : D → ℝ} (hf1 : ∑ d, f d = 1) {c : D → ℕ}
    (hcx : ∀ d, (c d : ℝ) ≤ N * f d) {κ : ℝ} (hn : (1 - κ) * N ≤ ((∑ d, c d : ℕ) : ℝ))
    (d : D) : N * f d - κ * N ≤ c d := by
  push_cast at hn
  have h1 : ∑ e ∈ Finset.univ.erase d, (c e : ℝ) ≤ ∑ e ∈ Finset.univ.erase d, (N:ℝ) * f e :=
    Finset.sum_le_sum fun e _ => hcx e
  have h2 := Finset.add_sum_erase Finset.univ (fun e => (c e : ℝ)) (Finset.mem_univ d)
  have h3 := Finset.add_sum_erase Finset.univ (fun e => (N:ℝ) * f e) (Finset.mem_univ d)
  have h4 : ∑ e, (N:ℝ) * f e = N := by rw [← Finset.mul_sum, hf1, mul_one]
  try simp only at h2 h3
  linarith


/-! ### Splitting a signed sum around one state -/

lemma sum_split (θ X : Fin J → ℝ) (j0 : Fin J) (v T : ℝ) (hX0 : ∀ j, 0 ≤ X j)
    (hX : ∀ k, k ≠ j0 → X k ≤ T) (hT : 0 ≤ T) :
    ∑ j, (θ j - v) * X j ≤ (θ j0 - v) * X j0 + (∑ k, |θ k - v|) * T := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  have h1 : ∑ j ∈ Finset.univ.erase j0, (θ j - v) * X j ≤ ∑ j, |θ j - v| * T := by
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j _ _ => mul_nonneg (abs_nonneg _) hT)
    have hj' := Finset.ne_of_mem_erase hj
    calc (θ j - v) * X j ≤ |θ j - v| * X j := mul_le_mul_of_nonneg_right (le_abs_self _) (hX0 j)
      _ ≤ |θ j - v| * T := mul_le_mul_of_nonneg_left (hX j hj') (abs_nonneg _)
  rw [← Finset.sum_mul] at h1
  linarith

/-! ### A complete-looking message is explained by `θ_{j₀}` -/

lemma near_bound (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGNN : IsDataCountLaw N GN)
    (hGNpos : ∀ n ≤ N, 0 < GN n) (hreg : Regular G) {j0 : Fin J} {v η κ ρr : ℝ} (hη0 : 0 < η)
    (hθ : G.θ j0 - v ≤ -(3 * η)) (hρrB : ρr * ∑ k, |G.θ k - v| ≤ η * G.prior j0) (hρr : 0 ≤ ρr)
    (hrat : ∀ k, k ≠ j0 → ∀ c : D → ℕ, (∀ d, (c d : ℝ) ≤ N * G.f j0 d) →
      (∀ d, N * G.f j0 d - κ * N ≤ c d) → ∏ d, G.f k d ^ c d ≤ ρr * ∏ d, G.f j0 d ^ c d)
    {cs : D → ℕ} (hcs : cs ∈ countTypes D N) (hcx : ∀ d, (cs d : ℝ) ≤ N * G.f j0 d)
    (hlo : ∀ d, N * G.f j0 d - κ * N ≤ cs d) :
    0 < finPrior G GN cs ∧ ∑ j, finWeight G GN cs j * G.θ j < v * finPrior G GN cs := by
  have hpj0 := hreg.1 j0
  have hPj : 0 < ∏ d, G.f j0 d ^ cs d := by
    apply Finset.prod_pos
    intro d _
    rcases (G.f_nonneg j0 d).lt_or_eq with h | h
    · exact pow_pos h _
    · have h1 := hcx d
      rw [← h, mul_zero] at h1
      have : cs d = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
      rw [this, pow_zero]; exact one_pos
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = (Nat.multinomial Finset.univ cs : ℝ) * GN (∑ d, cs d) *
      ∏ d, G.f j0 d ^ cs d := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by
    have := hGNpos _ (sum_le_N hcs)
    have : (0:ℝ) < Nat.multinomial Finset.univ cs := by exact_mod_cast Nat.multinomial_pos _ _
    rw [hZdef]; positivity
  have hWj0 : finWeight G GN cs j0 = G.prior j0 * Z := by
    unfold finWeight; rw [hZdef]; ring
  have hW : ∀ k, k ≠ j0 → finWeight G GN cs k ≤ ρr * Z := by
    intro k hk
    have h1 := hrat k hk cs hcx hlo
    have hM0 : 0 ≤ (Nat.multinomial Finset.univ cs : ℝ) * GN (∑ d, cs d) :=
      mul_nonneg (Nat.cast_nonneg _) (hGNN.1 _)
    have hPk0 : 0 ≤ ∏ d, G.f k d ^ cs d :=
      Finset.prod_nonneg fun d _ => pow_nonneg (G.f_nonneg k d) _
    have e1 : finWeight G GN cs k = ((Nat.multinomial Finset.univ cs : ℝ) * GN (∑ d, cs d)) *
        (G.prior k * ∏ d, G.f k d ^ cs d) := by
      unfold finWeight; ring
    have e2 : ρr * Z = ((Nat.multinomial Finset.univ cs : ℝ) * GN (∑ d, cs d)) *
        (ρr * ∏ d, G.f j0 d ^ cs d) := by rw [hZdef]; ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ hM0
    calc G.prior k * ∏ d, G.f k d ^ cs d ≤ 1 * ∏ d, G.f k d ^ cs d :=
          mul_le_mul_of_nonneg_right (prior_le_one G k) hPk0
      _ = ∏ d, G.f k d ^ cs d := one_mul _
      _ ≤ ρr * ∏ d, G.f j0 d ^ cs d := h1
  have hq : 0 < finPrior G GN cs := by
    unfold finPrior
    have := Finset.single_le_sum (fun j _ => finWeight_nonneg G hGNN cs j) (Finset.mem_univ j0)
    rw [hWj0] at this
    have : 0 < G.prior j0 * Z := mul_pos hpj0 hZ0
    linarith
  refine ⟨hq, ?_⟩
  have hs := sum_split G.θ (fun j => finWeight G GN cs j) j0 v (ρr * Z)
    (fun j => finWeight_nonneg G hGNN cs j) hW (mul_nonneg hρr hZ0.le)
  try simp only at hs
  rw [hWj0] at hs
  have h2 : (G.θ j0 - v) * (G.prior j0 * Z) ≤ -(3 * η) * (G.prior j0 * Z) :=
    mul_le_mul_of_nonneg_right hθ (mul_nonneg hpj0.le hZ0.le)
  have h3 : (∑ k, |G.θ k - v|) * (ρr * Z) ≤ η * G.prior j0 * Z := by
    have : (∑ k, |G.θ k - v|) * (ρr * Z) = (ρr * ∑ k, |G.θ k - v|) * Z := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hρrB hZ0.le
  have h4 : 0 < η * G.prior j0 * Z := by positivity
  have e : ∑ j, finWeight G GN cs j * G.θ j - v * finPrior G GN cs =
      ∑ j, (G.θ j - v) * finWeight G GN cs j := by
    unfold finPrior
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h5 : -(3 * η) * (G.prior j0 * Z) = -(3 * (η * G.prior j0 * Z)) := by ring
  linarith

/-! ### Method of types near the full sample -/

lemma types_lower (G : Game J D) {N : ℕ} (hN1 : 1 ≤ N) {j0 : Fin J} {κ δ φ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ12 : κ ≤ 1/2) (hφ0 : 0 < φ)
    (hφ : ∀ d, 0 < G.f j0 d → φ ≤ G.f j0 d)
    (hchi : (Fintype.card D : ℝ) * (4 * κ ^ 2 / φ) ≤ δ ^ 2 / 16)
    {c : D → ℕ} (hcx : ∀ d, (c d : ℝ) ≤ N * G.f j0 d)
    (hn : (1 - κ) * N ≤ ((∑ d, c d : ℕ) : ℝ)) (hnN : ∑ d, c d ≤ N) :
    (((N:ℝ) + 1) ^ Fintype.card D)⁻¹ * Real.exp (-(δ ^ 2 / 16 * N)) ≤
      (Nat.multinomial Finset.univ c : ℝ) * ∏ d, G.f j0 d ^ c d := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN1
  have hzero : ∀ d, G.f j0 d = 0 → c d = 0 := by
    intro d h
    have h1 := hcx d
    rw [h, mul_zero] at h1
    exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
  have hmt := MethodOfTypes.multinomial_prob_lower (G.f j0) (G.f_nonneg j0) (G.f_sum j0) c hzero
  refine le_trans ?_ hmt
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = ∑ d, c d := ⟨_, rfl⟩
  rw [← hndef] at hn hnN ⊢
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hnpos : (N : ℝ) / 2 ≤ n := by nlinarith
  have hn0 : (0:ℝ) < n := by linarith
  have hlo := lo_of_sum (G.f_sum j0) hcx (hndef ▸ hn)
  have hterm : ∀ d, ((c d : ℝ) / n - G.f j0 d) ^ 2 / G.f j0 d ≤ 4 * κ ^ 2 / φ := by
    intro d
    rcases (G.f_nonneg j0 d).lt_or_eq with hp | hp
    · have hup : (c d : ℝ) - n * G.f j0 d ≤ 2 * κ * n := by
        have h1 := hcx d
        have h2 := f_le_one G j0 d
        have h3 : ((N:ℝ) - n) * G.f j0 d ≤ (N:ℝ) - n := mul_le_of_le_one_right (by linarith) h2
        nlinarith
      have hdn : -(2 * κ * n) ≤ (c d : ℝ) - n * G.f j0 d := by
        have h1 := hlo d
        have h3 : 0 ≤ ((N:ℝ) - n) * G.f j0 d := mul_nonneg (by linarith) hp.le
        nlinarith
      have he : (c d : ℝ) / n - G.f j0 d = ((c d : ℝ) - n * G.f j0 d) / n := by
        field_simp
      have habs : |(c d : ℝ) / n - G.f j0 d| ≤ 2 * κ := by
        rw [he, abs_div, abs_of_pos hn0, div_le_iff₀ hn0, abs_le]
        constructor <;> linarith
      have hsq : ((c d : ℝ) / n - G.f j0 d) ^ 2 ≤ 4 * κ ^ 2 := by
        have := sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
        nlinarith
      calc ((c d : ℝ) / n - G.f j0 d) ^ 2 / G.f j0 d ≤ ((c d : ℝ) / n - G.f j0 d) ^ 2 / φ :=
            div_le_div_of_nonneg_left (sq_nonneg _) hφ0 (hφ d hp)
        _ ≤ 4 * κ ^ 2 / φ := div_le_div_of_nonneg_right hsq hφ0.le
    · rw [← hp, div_zero]; positivity
  have hchi2 : ∑ d, ((c d : ℝ) / n - G.f j0 d) ^ 2 / G.f j0 d ≤ δ ^ 2 / 16 := by
    calc ∑ d, ((c d : ℝ) / n - G.f j0 d) ^ 2 / G.f j0 d ≤ ∑ _d : D, 4 * κ ^ 2 / φ :=
          Finset.sum_le_sum fun d _ => hterm d
      _ = (Fintype.card D : ℝ) * (4 * κ ^ 2 / φ) := by simp
      _ ≤ δ ^ 2 / 16 := hchi
  have hchi0 : 0 ≤ ∑ d, ((c d : ℝ) / n - G.f j0 d) ^ 2 / G.f j0 d :=
    Finset.sum_nonneg fun d _ => div_nonneg (sq_nonneg _) (G.f_nonneg j0 d)
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · apply Real.exp_le_exp.mpr
    have : (n : ℝ) * ∑ d, ((c d : ℝ) / n - G.f j0 d) ^ 2 / G.f j0 d ≤ δ ^ 2 / 16 * N := by
      calc (n : ℝ) * ∑ d, ((c d : ℝ) / n - G.f j0 d) ^ 2 / G.f j0 d
          ≤ N * ∑ d, ((c d : ℝ) / n - G.f j0 d) ^ 2 / G.f j0 d :=
            mul_le_mul_of_nonneg_right hnR hchi0
        _ ≤ N * (δ ^ 2 / 16) := mul_le_mul_of_nonneg_left hchi2 hN'.le
        _ = δ ^ 2 / 16 * N := by ring
    linarith

/-! ### Mass of the corner above a witness -/

lemma window_lower (G : Game J D) {N : ℕ} {GN : ℕ → ℝ} (hGNN : IsDataCountLaw N GN)
    {j0 : Fin J} {Kn : ℝ} (hKn : 0 ≤ Kn) (Wn : Finset ℕ) (P : Finset (D → ℕ))
    {cs cx : D → ℕ} (hcsx : cs ≤ cx)
    (hwin : ∀ n ∈ Wn, ∑ d, cs d ≤ n ∧ n ≤ ∑ d, cx d)
    (hP : ∀ c, cs ≤ c → c ≤ cx → c ∈ P)
    (hK : ∀ c, cs ≤ c → c ≤ cx → ∑ d, c d ∈ Wn →
      Kn ≤ (Nat.multinomial Finset.univ c : ℝ) * ∏ d, G.f j0 d ^ c d) :
    G.prior j0 * Kn * ∑ n ∈ Wn, GN n ≤ ∑ c ∈ P, finWeight G GN c j0 := by
  classical
  have hch : ∀ n, ∃ c : D → ℕ, n ∈ Wn → cs ≤ c ∧ c ≤ cx ∧ ∑ d, c d = n := by
    intro n
    by_cases hn : n ∈ Wn
    · obtain ⟨h1, h2⟩ := hwin n hn
      obtain ⟨c, hc⟩ := ivt (n - ∑ d, cs d) cs cx hcsx n (by omega) h2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose cc hcc using hch
  have hinj : Set.InjOn cc Wn := by
    intro n hn m hm h
    have h1 := (hcc n hn).2.2
    have h2 := (hcc m hm).2.2
    rw [h] at h1
    omega
  calc G.prior j0 * Kn * ∑ n ∈ Wn, GN n = ∑ n ∈ Wn, G.prior j0 * GN n * Kn := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ ∑ n ∈ Wn, finWeight G GN (cc n) j0 := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨h1, h2, h3⟩ := hcc n hn
        have hk := hK (cc n) h1 h2 (by rw [h3]; exact hn)
        unfold finWeight
        rw [h3]
        have : 0 ≤ G.prior j0 * GN n := mul_nonneg (G.prior_nonneg j0) (hGNN.1 n)
        calc G.prior j0 * GN n * Kn ≤ G.prior j0 * GN n *
              ((Nat.multinomial Finset.univ (cc n) : ℝ) * ∏ d, G.f j0 d ^ cc n d) :=
            mul_le_mul_of_nonneg_left hk this
          _ = _ := by ring
    _ = ∑ c ∈ Wn.image cc, finWeight G GN c j0 := (Finset.sum_image (f := fun c => finWeight G GN c j0) hinj).symm
    _ ≤ ∑ c ∈ P, finWeight G GN c j0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro c hc
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hc
          exact hP _ (hcc n hn).1 (hcc n hn).2.1
        · intro c _ _; exact finWeight_nonneg G hGNN c j0


/-! ### A small witness: the upper pool is dominated by `θ_{j₀}` -/

lemma far_bound (G : Game J D) {N : ℕ} (hN1 : 1 ≤ N) {GN : ℕ → ℝ} (hGNN : IsDataCountLaw N GN)
    (σ : (D → ℕ) → (D → ℕ) → ℝ) (β : (D → ℕ) → Fin J → ℝ) (hTL : IsTruthLeaning G N GN σ β)
    {j0 : Fin J} {v δ κ Kn Iκ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hκ0 : 0 < κ)
    (hexcl : ∀ k, k ≠ j0 → ∀ c ∈ countTypes D N, (∀ d, (c d : ℝ) ≤ N * G.f j0 d) →
      ¬ Atyp G N δ k c → (∀ d, G.f k d = 0 → c d = 0) → finTypeOutcome G N β c < v)
    {cs : D → ℕ} (hcs : cs ∈ countTypes D N) (hcx : ∀ d, (cs d : ℝ) ≤ N * G.f j0 d)
    (hπcs : v ≤ finTypeOutcome G N β cs) (hfar : ((∑ d, cs d : ℕ) : ℝ) < (1 - κ) * N)
    (hK : ∀ c : D → ℕ, (∀ d, (c d : ℝ) ≤ N * G.f j0 d) → (1 - κ) * N ≤ ((∑ d, c d : ℕ) : ℝ) →
      ∑ d, c d ≤ N → Kn ≤ (Nat.multinomial Finset.univ c : ℝ) * ∏ d, G.f j0 d ^ c d)
    (hKn : 0 ≤ Kn)
    (hwinGN : Iκ / 2 < ∑ n ∈ (Finset.range (N + 1)).filter
      (fun n : ℕ => 1 - κ < (n : ℝ) / N ∧ (n : ℝ) / N ≤ 1 - κ / 2), GN n)
    (hbig : (Fintype.card D : ℝ) ≤ κ / 2 * N) :
    ∃ X0, G.prior j0 * Kn * (Iκ / 2) ≤ X0 ∧
      0 ≤ (G.θ j0 - v) * X0 + (∑ k, |G.θ k - v|) *
        (2 * Fintype.card D * Real.exp (-(δ ^ 2 * N / 4))) := by
  classical
  have hN' : (0:ℝ) < N := by exact_mod_cast hN1
  -- the largest complete count vector below `N f_{j₀}`
  set cx : D → ℕ := fun d => ⌊(N:ℝ) * G.f j0 d⌋₊ with hcxdef
  have hcxle : ∀ d, (cx d : ℝ) ≤ N * G.f j0 d := fun d =>
    Nat.floor_le (mul_nonneg hN'.le (G.f_nonneg j0 d))
  have hcxgt : ∀ d, (N:ℝ) * G.f j0 d - 1 < cx d := fun d => by
    have := Nat.lt_floor_add_one ((N:ℝ) * G.f j0 d); simp only [cx]; linarith
  have hfsum : ∑ d, (N:ℝ) * G.f j0 d = N := by rw [← Finset.mul_sum, G.f_sum, mul_one]
  have hcxsum : (N:ℝ) - Fintype.card D ≤ ((∑ d, cx d : ℕ) : ℝ) := by
    push_cast
    have := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => (hcxgt d).le
    rw [Finset.sum_sub_distrib, hfsum] at this
    simpa using this
  have hcxN : ∑ d, cx d ≤ N := by
    have : ((∑ d, cx d : ℕ) : ℝ) ≤ N := by
      push_cast; rw [← hfsum]; exact Finset.sum_le_sum fun d _ => hcxle d
    exact_mod_cast this
  have hcxmem : cx ∈ countTypes D N := by
    unfold countTypes
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun d => Finset.mem_range.mpr ?_, hcxN⟩
    have := Finset.single_le_sum (f := cx) (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
    omega
  have hcsle : cs ≤ cx := fun d => Nat.le_floor (hcx d)
  -- the finite upper pool of types below `N f_{j₀}`
  set M : Set (D → ℕ) := {m | ∃ d, (N:ℝ) * G.f j0 d < m d} with hM
  have hsep := (finite_separation G N hN1 GN hGNN σ β hTL v M).1
  obtain ⟨P, hPmem, hsep'⟩ : ∃ P : Finset (D → ℕ), (∀ c, c ∈ P ↔ c ∈ countTypes D N ∧
      (v ≤ finTypeOutcome G N β c ∧ ¬ ∃ m ∈ M, m ≤ c)) ∧
      v * ∑ c ∈ P, finPrior G GN c ≤ ∑ c ∈ P, ∑ j, finWeight G GN c j * G.θ j :=
    ⟨_, fun c => Finset.mem_filter, hsep⟩
  have hPsub : P ⊆ countTypes D N := fun c hc => ((hPmem c).mp hc).1
  have hPx : ∀ c ∈ P, ∀ d, (c d : ℝ) ≤ N * G.f j0 d := by
    intro c hc d
    obtain ⟨-, -, hm⟩ := (hPmem c).mp hc
    by_contra h
    push Not at h
    exact hm ⟨c, ⟨d, h⟩, le_rfl⟩
  set T := 2 * (Fintype.card D : ℝ) * Real.exp (-(δ ^ 2 * N / 4)) with hT
  have hT0 : 0 ≤ T := by positivity
  -- other states: only atypical types remain
  have hXk : ∀ k, k ≠ j0 → ∑ c ∈ P, finWeight G GN c k ≤ T := by
    intro k hk
    have hz : ∀ c ∈ P.filter (fun c => ¬ Atyp G N δ k c), finWeight G GN c k = 0 := by
      intro c hc
      rw [Finset.mem_filter] at hc
      by_contra hW
      obtain ⟨hc', hcv, -⟩ := (hPmem c).mp hc.1
      have := hexcl k hk c hc' (hPx c hc.1) hc.2 (zero_of_weight G GN hW)
      linarith
    rw [← Finset.sum_filter_add_sum_filter_not P (fun c => Atyp G N δ k c),
      Finset.sum_eq_zero hz, add_zero]
    calc ∑ c ∈ P.filter (fun c => Atyp G N δ k c), finWeight G GN c k
        ≤ ∑ c ∈ (countTypes D N).filter (fun c => Atyp G N δ k c), finWeight G GN c k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hPsub)
            fun c _ _ => finWeight_nonneg G hGNN c k
      _ ≤ 2 * Fintype.card D * G.prior k * Real.exp (-(δ ^ 2 * N / 4)) := by
          convert conc' G hGNN k hδ0 hδ1 using 2
      _ ≤ T := by
          rw [hT]
          have h1 := prior_le_one G k
          have h2 : 0 ≤ 2 * (Fintype.card D : ℝ) * Real.exp (-(δ ^ 2 * N / 4)) := by positivity
          nlinarith
  -- the window of sizes between the witness and the full vector
  set Wn := (Finset.range (N + 1)).filter
    (fun n : ℕ => 1 - κ < (n : ℝ) / N ∧ (n : ℝ) / N ≤ 1 - κ / 2) with hWn
  have hwin : ∀ n ∈ Wn, ∑ d, cs d ≤ n ∧ n ≤ ∑ d, cx d := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨-, h1, h2⟩ := hn
    rw [lt_div_iff₀ hN'] at h1
    rw [div_le_iff₀ hN'] at h2
    constructor
    · have : ((∑ d, cs d : ℕ) : ℝ) < n := by linarith
      exact_mod_cast this.le
    · have : (n : ℝ) ≤ ((∑ d, cx d : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
  have hX0 := window_lower G hGNN hKn Wn P hcsle hwin
    (fun c h1 h2 => (hPmem c).mpr ⟨mem_of_le hcxmem h2,
      hπcs.trans (fto_mono G hN1 β hcs h1), by
        rintro ⟨m, ⟨d, hd⟩, hle⟩
        have : (m d : ℝ) ≤ cx d := by exact_mod_cast (hle d).trans (h2 d)
        linarith [hcxle d]⟩)
    (fun c h1 h2 h3 => by
      have hcxc : ∀ d, (c d : ℝ) ≤ N * G.f j0 d := fun d =>
        le_trans (by exact_mod_cast h2 d) (hcxle d)
      rw [hWn, Finset.mem_filter] at h3
      obtain ⟨h3a, h3b, -⟩ := h3
      rw [lt_div_iff₀ hN'] at h3b
      exact hK c hcxc h3b.le (by rw [Finset.mem_range] at h3a; omega))
  refine ⟨∑ c ∈ P, finWeight G GN c j0, ?_, ?_⟩
  · have : G.prior j0 * Kn * (Iκ / 2) ≤ G.prior j0 * Kn * ∑ n ∈ Wn, GN n :=
      mul_le_mul_of_nonneg_left hwinGN.le (mul_nonneg (G.prior_nonneg j0) hKn)
    linarith
  · have hs := sum_split G.θ (fun j => ∑ c ∈ P, finWeight G GN c j) j0 v T
      (fun j => Finset.sum_nonneg fun c _ => finWeight_nonneg G hGNN c j) hXk hT0
    have hid : ∑ c ∈ P, ∑ j, finWeight G GN c j * G.θ j - v * ∑ c ∈ P, finPrior G GN c =
        ∑ j, (G.θ j - v) * ∑ c ∈ P, finWeight G GN c j := by
      unfold finPrior
      simp_rw [Finset.mul_sum]
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
    have : 0 ≤ ∑ j, (G.θ j - v) * ∑ c ∈ P, finWeight G GN c j := by linarith
    linarith

end UPT

open SelDisclosure UPT in
theorem top_case {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (hreg : Regular G) (GN : ℕ → ℕ → ℝ)
    (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N))
    (hGNpos : ∀ N, 1 ≤ N → ∀ n ≤ N, 0 < GN N n)
    (hlim : IsLimitGame G GN)
    (σN : ℕ → (D → ℕ) → (D → ℕ) → ℝ) (βN : ℕ → (D → ℕ) → Fin J → ℝ)
    (hTL : ∀ N, 1 ≤ N → IsTruthLeaning G N (GN N) (σN N) (βN N))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (j0 : Fin J) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, finOutcome G N (βN N) (dataset G (1, j0)) < uhat G β j0 1 + ε := by
  classical
  set w := uhat G β j0 1 with hw
  set η := ε / 4 with hη
  have hη0 : 0 < η := by positivity
  set v := w + 3 * η with hv
  have hθ : G.θ j0 ≤ w := theta_le_top G hG hreg hσ j0
  obtain ⟨φ, hφ0, hφ⟩ := fmin G
  obtain ⟨d0, hd0⟩ : ∃ d, 0 < G.f j0 d := by
    by_contra h
    push Not at h
    have : ∑ d, G.f j0 d ≤ 0 := Finset.sum_nonpos fun d _ => h d
    rw [G.f_sum] at this; linarith
  have hφ1 : φ ≤ 1 := (hφ j0 d0 hd0).trans (f_le_one G j0 d0)
  have hpj0 := hreg.1 j0
  set B := ∑ k, |G.θ k - v| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => abs_nonneg _
  -- interior points of small outcome on the other rays
  have hpts : ∀ k, ∃ a ∈ Set.Ioo (0:ℝ) 1, ∃ r > 0, (k ≠ j0 → 0 < nu (G.f j0) (G.f k) →
      nu (G.f j0) (G.f k) + 2 * r ≤ a ∧ uhat G β k a < w + η) := by
    intro k
    by_cases hk : k ≠ j0 ∧ 0 < nu (G.f j0) (G.f k)
    · obtain ⟨hk, hν⟩ := hk
      set ν := nu (G.f j0) (G.f k) with hνdef
      have hν1 : ν < 1 := nu_lt_one G hreg hk
      obtain ⟨-, hνf⟩ := nu_mem (G.f j0) (G.f k) (G.f_nonneg j0) (G.f_nonneg k)
      have hle : uhat G β k ν ≤ w :=
        uhat_le_of_canSend hσ (s := (ν, k)) (t := (1, j0)) ⟨hν.le, hν1.le⟩ ⟨zero_le_one, le_rfl⟩
          ⟨fun d => mul_nonneg hν.le (G.f_nonneg k d), fun d => by
            simp only [dataset]; linarith [hνf d]⟩
      have hc := outcome_continuous_v2 G hG hreg σ β hσ k ν ⟨hν, hν1.le⟩
      rw [Metric.continuousWithinAt_iff] at hc
      obtain ⟨r, hr, hcr⟩ := hc η hη0
      have h1 : ν < min ((ν + 1) / 2) (ν + r / 2) := lt_min (by linarith) (by linarith)
      have h2 : min ((ν + 1) / 2) (ν + r / 2) < 1 :=
        lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hd : dist (min ((ν + 1) / 2) (ν + r / 2)) ν < r := by
        rw [Real.dist_eq, abs_lt]
        constructor
        · linarith
        · linarith [min_le_right ((ν + 1) / 2) (ν + r / 2)]
      have := hcr ⟨by linarith, h2.le⟩ hd
      rw [Real.dist_eq, abs_lt] at this
      refine ⟨min ((ν + 1) / 2) (ν + r / 2), ⟨by linarith, h2⟩,
        (min ((ν + 1) / 2) (ν + r / 2) - ν) / 2, by linarith, fun _ _ => ⟨by linarith, ?_⟩⟩
      linarith [this.2]
    · exact ⟨1/2, ⟨by norm_num, by norm_num⟩, 1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose a ha r hr hpt using hpts
  set ρ := min (φ / 4) (Finset.univ.inf' ⟨j0, Finset.mem_univ _⟩ r) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun k _ => hr k)
  have hρr : ∀ k, ρ ≤ r k := fun k =>
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))
  have h4ρ : 4 * ρ ≤ φ := by
    have := min_le_left (φ / 4) (Finset.univ.inf' ⟨j0, Finset.mem_univ _⟩ r); linarith
  set δ := min 1 (ρ * φ) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (mul_pos hρ0 hφ0)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδρ : ∀ k d, 0 < G.f k d → δ ≤ ρ * G.f k d := fun k d h =>
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hφ k d h) hρ0.le)
  -- likelihood ratios against `f_{j₀}`
  have hrat : ∀ k, ∃ κ > 0, ∃ L > 0, (k ≠ j0 → ∀ N : ℕ, 1 ≤ N → ∀ c : D → ℕ,
      (∀ d, (c d : ℝ) ≤ N * G.f j0 d) → (∀ d, N * G.f j0 d - κ * N ≤ c d) →
      ∏ d, G.f k d ^ c d ≤ Real.exp (-(L * N)) * ∏ d, G.f j0 d ^ c d) := by
    intro k
    by_cases hk : k = j0
    · exact ⟨1, one_pos, 1, one_pos, fun h => absurd hk h⟩
    · have hne : G.f j0 ≠ G.f k := fun h => hk (hreg.2.1 h).symm
      obtain ⟨κ, hκ, L, hL, h⟩ := ratio (G.f j0) (G.f k) (G.f_nonneg j0) (G.f_sum j0)
        (G.f_nonneg k) (G.f_sum k) hne
      exact ⟨κ, hκ, L, hL, fun _ => h⟩
  choose κk hκk L hL hratk using hrat
  set κ := min (1/2) (min (δ * φ / (8 * ((Fintype.card D : ℝ) + 1)))
    (Finset.univ.inf' ⟨j0, Finset.mem_univ _⟩ κk)) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (lt_min (by positivity)
    ((Finset.lt_inf'_iff _).mpr fun k _ => hκk k))
  have hκ12 : κ ≤ 1/2 := min_le_left _ _
  have hκk' : ∀ k, κ ≤ κk k := fun k =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k)))
  have hκδ : κ ≤ δ * φ / (8 * ((Fintype.card D : ℝ) + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hchi : (Fintype.card D : ℝ) * (4 * κ ^ 2 / φ) ≤ δ ^ 2 / 16 := by
    have hD0 : (0:ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
    have h1 : κ * (8 * ((Fintype.card D : ℝ) + 1)) ≤ δ * φ := (le_div_iff₀ (by positivity)).mp hκδ
    have h2 : (κ * (8 * ((Fintype.card D : ℝ) + 1))) ^ 2 ≤ (δ * φ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 64 * (Fintype.card D : ℝ) * κ ^ 2 ≤ δ ^ 2 * φ := by
      have h5 : (δ * φ) ^ 2 ≤ δ ^ 2 * φ := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      have h6 : 64 * (Fintype.card D : ℝ) * κ ^ 2 ≤ (κ * (8 * ((Fintype.card D : ℝ) + 1))) ^ 2 := by
        nlinarith [sq_nonneg κ]
      linarith
    rw [show (Fintype.card D : ℝ) * (4 * κ ^ 2 / φ) = (64 * (Fintype.card D : ℝ) * κ ^ 2) / (16 * φ)
      by field_simp; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hIκ : 0 < ∫ x in (1 - κ)..(1 - κ / 2), G.g j0 x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (G.g_integrable j0).intervalIntegrable
      (fun x hx => hreg.2.2 j0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by linarith)
  set Iκ := ∫ x in (1 - κ)..(1 - κ / 2), G.g j0 x with hIκdef
  obtain ⟨N₀, hN₀⟩ := limitGame_interval G hG GN hGN hlim j0 (Iκ / 2) (by positivity)
  have Eint : ∀ᶠ N in atTop, ∀ k,
      finOutcome G N (βN N) (dataset G (a k, k)) < uhat G β k (a k) + η := by
    rw [eventually_all]
    intro k
    exact theorem_14_upper_interior G hG hreg GN hGN hGNpos hlim σN βN hTL σ β hσ (a k, k) (ha k)
      η hη0
  have Ehalf := theorem_14_upper_interior G hG hreg GN hGN hGNpos hlim σN βN hTL σ β hσ
    ((1:ℝ)/2, j0) ⟨by norm_num, by norm_num⟩ η hη0
  set ρr := η * G.prior j0 / (B + 1) with hρrdef
  have hρr0 : 0 < ρr := by positivity
  have Erat : ∀ᶠ N : ℕ in atTop, ∀ k, Real.exp (-(L k * N)) < ρr := by
    rw [eventually_all]
    intro k
    have : Tendsto (fun N : ℕ => Real.exp (-(L k * N))) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      apply tendsto_neg_atTop_atBot.comp
      exact Tendsto.const_mul_atTop (hL k) tendsto_natCast_atTop_atTop
    exact this.eventually (gt_mem_nhds hρr0)
  have Ebig : ∀ᶠ N : ℕ in atTop, 2 * (Fintype.card D : ℝ) / κ ≤ N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have Edom : ∀ᶠ N : ℕ in atTop, B * (2 * (Fintype.card D : ℝ)) *
      (((N:ℝ) + 1) ^ Fintype.card D * Real.exp (-(3 * δ ^ 2 / 16 * N))) <
      3 * η * G.prior j0 * (Iκ / 2) := by
    have := (poly_exp (Fintype.card D) (a := 3 * δ ^ 2 / 16) (by positivity)).const_mul
      (B * (2 * (Fintype.card D : ℝ)))
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N₀, Eint, Ehalf, Erat, Ebig, Edom]
    with N hN1 hNN₀ hint hhalf hrat' hbig hdom
  by_contra hcon
  push Not at hcon
  have hGNN := hGN N hN1
  have hN' : (0:ℝ) < N := by exact_mod_cast hN1
  have hhalf' : outcomeAt G β (dataset G ((1:ℝ)/2, j0)) ≤ w :=
    uhat_mono hσ j0 (by norm_num) (by norm_num) le_rfl
  have hθv : G.θ j0 - v ≤ -(3 * η) := by linarith
  -- a finite message below `f_{j₀}` paying more than `v`
  obtain ⟨cs, hcs, hcsx, hcsv⟩ : ∃ c, c ∈ countTypes D N ∧
      (∀ d, (c d : ℝ) / N ≤ dataset G (1, j0) d) ∧ v < postMean G (βN N) c := by
    have hlt : v < finOutcome G N (βN N) (dataset G (1, j0)) := by linarith
    unfold finOutcome at hlt
    have hne : (postMean G (βN N) '' {c | c ∈ countTypes D N ∧
        ∀ d, (c d : ℝ) / N ≤ dataset G (1, j0) d}).Nonempty :=
      ⟨_, 0, ⟨zero_mem N, fun d => by
        simp only [Pi.zero_apply, Nat.cast_zero, zero_div, dataset]
        exact mul_nonneg zero_le_one (G.f_nonneg j0 d)⟩, rfl⟩
    obtain ⟨_, ⟨c, hc, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨c, hc.1, hc.2, h⟩
  have hcx : ∀ d, (cs d : ℝ) ≤ N * G.f j0 d := by
    intro d
    have := hcsx d
    simp only [dataset, one_mul] at this
    rwa [div_le_iff₀ hN', mul_comm] at this
  have hπcs : v < finTypeOutcome G N (βN N) cs := hcsv.trans_le (pm_le_fto G N (βN N) hcs)
  have hρrB : ρr * B ≤ η * G.prior j0 := by
    rw [hρrdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hη0 hpj0]
  by_cases hnear : (1 - κ) * N ≤ ((∑ d, cs d : ℕ) : ℝ)
  · -- near-complete witness: the likelihood ratio forces its value down to `θ_{j₀}`
    have hlo := lo_of_sum (G.f_sum j0) hcx hnear
    obtain ⟨hq, hlt⟩ := near_bound G hGNN (hGNpos N hN1) hreg hη0 hθv hρrB hρr0.le
      (fun k hk c hc1 hc2 => by
        have h1 := hratk k hk N hN1 c hc1 (fun d => by
          have := hc2 d
          have : κ * N ≤ κk k * N := mul_le_mul_of_nonneg_right (hκk' k) hN'.le
          linarith)
        have h0 : 0 ≤ ∏ d, G.f j0 d ^ c d :=
          Finset.prod_nonneg fun d _ => pow_nonneg (G.f_nonneg j0 d) _
        exact h1.trans (mul_le_mul_of_nonneg_right (hrat' k).le h0))
      hcs hcx hlo
    have hpm : postMean G (βN N) cs ≤
        (∑ j, finWeight G (GN N) cs j * G.θ j) / finPrior G (GN N) cs := by
      rw [finTL_reward G N hN1 (GN N) hGNN (σN N) (βN N) (hTL N hN1) cs hcs hq]
      exact min_le_right _ _
    have h2 : (∑ j, finWeight G (GN N) cs j * G.θ j) / finPrior G (GN N) cs < v :=
      (div_lt_iff₀ hq).mpr hlt
    linarith
  · push Not at hnear
    set Kn := (((N:ℝ) + 1) ^ Fintype.card D)⁻¹ * Real.exp (-(δ ^ 2 / 16 * N)) with hKn
    have hKn0 : 0 < Kn := by positivity
    have hwinGN : Iκ / 2 < ∑ n ∈ (Finset.range (N + 1)).filter
        (fun n : ℕ => 1 - κ < (n : ℝ) / N ∧ (n : ℝ) / N ≤ 1 - κ / 2), GN N n := by
      have := hN₀ N hNN₀ (1 - κ) (1 - κ / 2) (by linarith)
      rw [← hIκdef, abs_lt] at this
      linarith [this.1]
    have hbig' : (Fintype.card D : ℝ) ≤ κ / 2 * N := by
      have := (div_le_iff₀ hκ0).mp hbig
      linarith
    obtain ⟨X0, hX0, hsum⟩ := far_bound G hN1 hGNN (σN N) (βN N) (hTL N hN1) hδ0 hδ1 hκ0
      (fun k hk c hc hcx' htyp hz => excl G hN1 (βN N) (j0 := j0) (k := k) (a := a k) (v := v) hρ0 (hδρ k) (hφ j0) h4ρ
        (fun hν => by
          obtain ⟨h1, h2⟩ := hpt k hk hν
          have h3 := hint k
          exact ⟨by linarith [hρr k], by linarith⟩)
        (by linarith [hhalf]) hc hcx' htyp hz)
      hcs hcx hπcs.le hnear
      (fun c hc1 hc2 hc3 => types_lower G hN1 hκ0.le hκ12 hφ0 (hφ j0) hchi hc1 hc2 hc3)
      hKn0.le hwinGN hbig'
    have hX00 : 0 ≤ X0 := le_trans (by positivity) hX0
    have e : Real.exp (-(δ ^ 2 * N / 4)) =
        Kn * (((N:ℝ) + 1) ^ Fintype.card D * Real.exp (-(3 * δ ^ 2 / 16 * N))) := by
      have hne : ((N:ℝ) + 1) ^ Fintype.card D ≠ 0 := by positivity
      rw [hKn, show (((N:ℝ) + 1) ^ Fintype.card D)⁻¹ * Real.exp (-(δ ^ 2 / 16 * N)) *
          (((N:ℝ) + 1) ^ Fintype.card D * Real.exp (-(3 * δ ^ 2 / 16 * N))) =
          ((((N:ℝ) + 1) ^ Fintype.card D)⁻¹ * ((N:ℝ) + 1) ^ Fintype.card D) *
          (Real.exp (-(δ ^ 2 / 16 * N)) * Real.exp (-(3 * δ ^ 2 / 16 * N))) by ring,
        inv_mul_cancel₀ hne, one_mul, ← Real.exp_add]
      congr 1; ring
    have h1 : (G.θ j0 - v) * X0 ≤ -(3 * η) * X0 := mul_le_mul_of_nonneg_right hθv hX00
    have h2 : B * (2 * Fintype.card D * Real.exp (-(δ ^ 2 * N / 4))) =
        Kn * (B * (2 * (Fintype.card D : ℝ)) *
          (((N:ℝ) + 1) ^ Fintype.card D * Real.exp (-(3 * δ ^ 2 / 16 * N)))) := by
      rw [e]; ring
    have h3 := mul_lt_mul_of_pos_left hdom hKn0
    have h4 : -(3 * η) * X0 ≤ -(3 * η) * (G.prior j0 * Kn * (Iκ / 2)) :=
      mul_le_mul_of_nonpos_left hX0 (by linarith)
    have h5 : -(3 * η) * (G.prior j0 * Kn * (Iκ / 2)) = -(Kn * (3 * η * G.prior j0 * (Iκ / 2))) := by
      ring
    linarith

open SelDisclosure UPT in
theorem solution {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (hreg : Regular G) (GN : ℕ → ℕ → ℝ)
    (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N))
    (hGNpos : ∀ N, 1 ≤ N → ∀ n ≤ N, 0 < GN N n)
    (hlim : IsLimitGame G GN)
    (σN : ℕ → (D → ℕ) → (D → ℕ) → ℝ) (βN : ℕ → (D → ℕ) → Fin J → ℝ)
    (hTL : ∀ N, 1 ≤ N → IsTruthLeaning G N (GN N) (σN N) (βN N))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (t : ℝ × Fin J) (ht : t.1 ∈ Set.Ioc 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, finOutcome G N (βN N) (dataset G t) < outcomeAt G β (dataset G t) + ε := by
  obtain ⟨μ0, j0⟩ := t
  rcases ht.2.lt_or_eq with h | h
  · exact theorem_14_upper_interior G hG hreg GN hGN hGNpos hlim σN βN hTL σ β hσ (μ0, j0)
      ⟨ht.1, h⟩ ε hε
  · simp only at h
    subst h
    exact top_case G hG hreg GN hGN hGNpos hlim σN βN hTL σ β hσ j0 ε hε
