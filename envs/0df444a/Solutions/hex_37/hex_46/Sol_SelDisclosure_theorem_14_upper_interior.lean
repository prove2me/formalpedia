-- Prove2me | solution 1 for SelDisclosure.theorem_14_upper_interior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:12:44.485889+00:00
-- url     : https://prove2.me/submissions/2afe8ffb-4aaf-4557-917e-5978d629f40c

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

open MeasureTheory ProbabilityTheory Filter Topology

namespace UPI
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

end UPI

open SelDisclosure UPI in
theorem solution {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (hreg : Regular G) (GN : ℕ → ℕ → ℝ)
    (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N))
    (hGNpos : ∀ N, 1 ≤ N → ∀ n ≤ N, 0 < GN N n)
    (hlim : IsLimitGame G GN)
    (σN : ℕ → (D → ℕ) → (D → ℕ) → ℝ) (βN : ℕ → (D → ℕ) → Fin J → ℝ)
    (hTL : ∀ N, 1 ≤ N → IsTruthLeaning G N (GN N) (σN N) (βN N))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (t : ℝ × Fin J) (ht : t.1 ∈ Set.Ioo 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, finOutcome G N (βN N) (dataset G t) < outcomeAt G β (dataset G t) + ε := by
  obtain ⟨μ0, j0⟩ := t
  simp only at ht
  set w := outcomeAt G β (dataset G (μ0, j0)) with hw
  have hwu : uhat G β j0 μ0 = w := rfl
  set η := ε / 4 with hη
  have hη0 : 0 < η := by positivity
  -- a point `μ₂ > μ₀` where the outcome is still close to `w`
  obtain ⟨μ2, hμ2a, hμ2b, hμ2⟩ : ∃ μ2, μ0 < μ2 ∧ μ2 < 1 ∧ uhat G β j0 μ2 < w + η := by
    have hc := outcome_continuous_v2 G hG hreg σ β hσ j0 μ0 ⟨ht.1, ht.2.le⟩
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨r, hr, hcr⟩ := hc η hη0
    have h1 : μ0 < min ((μ0 + 1) / 2) (μ0 + r / 2) := lt_min (by linarith [ht.2]) (by linarith)
    have h2 : min ((μ0 + 1) / 2) (μ0 + r / 2) < 1 :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith [ht.2])
    refine ⟨min ((μ0 + 1) / 2) (μ0 + r / 2), h1, h2, ?_⟩
    have hmem : min ((μ0 + 1) / 2) (μ0 + r / 2) ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith [ht.1], h2.le⟩
    have hd : dist (min ((μ0 + 1) / 2) (μ0 + r / 2)) μ0 < r := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith
      · linarith [min_le_right ((μ0 + 1) / 2) (μ0 + r / 2)]
    have := hcr hmem hd
    rw [Real.dist_eq, abs_lt, hwu] at this
    linarith [this.2]
  set v := w + 3 * η with hv
  set v' := w + 2 * η with hv'
  have hint0 : 0 < ∫ x in μ0..μ2, G.g j0 x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (G.g_integrable j0).intervalIntegrable
      (fun x hx => hreg.2.2 j0 x ⟨ht.1.trans hx.1, hx.2.trans hμ2b⟩) hμ2a
  set C0 := G.prior j0 * ∫ x in μ0..μ2, G.g j0 x with hC0
  have hC0pos : 0 < C0 := mul_pos (hreg.1 j0) hint0
  obtain ⟨Mg, hMg0, hMg⟩ := gbound G hG
  obtain ⟨φ, hφ0, hφ⟩ := fmin G
  set B := ∑ k, |G.θ k - v| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => abs_nonneg _
  set τ := η * C0 / (4 * (B + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  set ρ := τ / (3 * (Mg + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  set δ := min 1 (ρ * φ) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (mul_pos hρ0 hφ0)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδρ : ∀ k d, 0 < G.f k d → δ ≤ ρ * G.f k d := fun k d h =>
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hφ k d h) hρ0.le)
  have E2 : ∀ᶠ N in atTop, ∀ k, ∀ a b : ℝ, a ≤ b →
      |H (GN N) N a b - ∫ x in a..b, G.g k x| < τ := by
    rw [eventually_all]
    intro k
    obtain ⟨N₀, hN₀⟩ := limitGame_interval G hG GN hGN hlim k τ hτ0
    filter_upwards [eventually_ge_atTop N₀] with N hN a b hab
    exact hN₀ N hN a b hab
  have E3 : ∀ᶠ N : ℕ in atTop, 2 * (Fintype.card D : ℝ) * Real.exp (-(δ ^ 2 * (N : ℝ) / 4)) < τ := by
    have : Tendsto (fun N : ℕ => 2 * (Fintype.card D : ℝ) * Real.exp (-(δ ^ 2 * N / 4))) atTop
        (𝓝 (2 * (Fintype.card D : ℝ) * 0)) := by
      apply Tendsto.const_mul
      apply Real.tendsto_exp_atBot.comp
      apply tendsto_neg_atTop_atBot.comp
      apply Tendsto.atTop_div_const (by norm_num)
      apply Tendsto.const_mul_atTop (by positivity)
      exact tendsto_natCast_atTop_atTop
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hτ0)
  filter_upwards [eventually_ge_atTop 1, E2, E3] with N hN1 hint hexp
  classical
  by_contra hcon
  push Not at hcon
  have hGNN := hGN N hN1
  have hN' : (0:ℝ) < N := by exact_mod_cast hN1
  -- a finite message below `μ₀ f_{j₀}` earning at least `v`
  obtain ⟨cs, hcs, hcsx, hcsv⟩ : ∃ c ∈ countTypes D N,
      (∀ d, (c d : ℝ) / N ≤ dataset G (μ0, j0) d) ∧ v ≤ finTypeOutcome G N (βN N) c := by
    by_contra hno
    push Not at hno
    have : finOutcome G N (βN N) (dataset G (μ0, j0)) ≤ v := by
      unfold finOutcome
      refine csSup_le ⟨_, 0, ⟨zero_mem N, fun d => ?_⟩, rfl⟩ ?_
      · simp only [Pi.zero_apply, Nat.cast_zero, zero_div, dataset]
        exact mul_nonneg ht.1.le (G.f_nonneg j0 d)
      · rintro _ ⟨c, ⟨hc, hcx⟩, rfl⟩
        exact (pm_le_fto G N (βN N) hc).trans (hno c hc hcx).le
    linarith
  set F' := frontier_v2 G β v' with hF'
  set M2 := Mpp G N (βN N) v with hM2
  have hF'0 : ∀ x ∈ F', 0 ≤ x := by
    rintro x ⟨k, μ, hμ, -, rfl⟩ d
    exact mul_nonneg hμ.1 (G.f_nonneg k d)
  -- the finite upper pool
  have hsep := (finite_separation G N hN1 (GN N) hGNN (σN N) (βN N) (hTL N hN1) v
    (Mfin F' N)).1
  obtain ⟨P, hPmem, hsep'⟩ : ∃ P : Finset (D → ℕ), (∀ c, c ∈ P ↔ c ∈ countTypes D N ∧
      (v ≤ finTypeOutcome G N (βN N) c ∧ ¬ ∃ m ∈ Mfin F' N, m ≤ c)) ∧
      v * ∑ c ∈ P, finPrior G (GN N) c ≤ ∑ c ∈ P, ∑ j, finWeight G (GN N) c j * G.θ j := by
    refine ⟨_, ?_, hsep⟩
    intro c
    exact Finset.mem_filter
  have hPsub : P ⊆ countTypes D N := fun c hc => ((hPmem c).mp hc).1
  -- thresholds
  set p : Fin J → ℝ := fun k => min (thr (upperSet G M2) k) 1 with hp
  set q : Fin J → ℝ := fun k => min (thr (upperSet G F') k) 1 with hq
  set I : Fin J → ℝ := fun k => ∫ x in p k..max (p k) (q k), G.g k x with hI
  have hI0 : ∀ k, 0 ≤ I k := fun k =>
    intervalIntegral.integral_nonneg (le_max_left _ _) fun x _ => G.g_nonneg k x
  -- the continuum lower pool
  set S := upperSet G M2 \ upperSet G F' with hS
  have hslice : ∀ k, typeLaw G (S ∩ {t | t.2 = k}) = ENNReal.ofReal (G.prior k * I k) :=
    fun k => slice_mass G S k (le_max_left _ _)
      (fun μ hμ h1 h2 => S_in G M2 F' k hμ h1 h2) (fun μ h => S_out G M2 F' k h)
  have h4 := (theorem_4_v2 G hG hreg σ β hσ v' M2).2
  have hpf := pool_formula G S I hI0 hslice
  have hin0 : (μ0, j0) ∈ upperSet G M2 :=
    ⟨⟨ht.1.le, ht.2.le⟩, fun d => (cs d : ℝ) / N, ⟨cs, hcs, hcsv, rfl⟩,
      fun d => by positivity, fun d => hcsx d⟩
  have hj0a : p j0 ≤ μ0 := (min_le_left _ _).trans (thr_le G M2 hin0)
  have hnot : (μ2, j0) ∉ upperSet G F' := by
    intro h
    have := (topPay hσ v' (μ2, j0) ⟨by linarith [ht.1], hμ2b.le⟩).mp h
    have h' : outcomeAt G β (dataset G (μ2, j0)) = uhat G β j0 μ2 := rfl
    linarith
  have hj0b : μ2 ≤ q j0 := by
    refine le_min ?_ hμ2b.le
    by_contra h
    push Not at h
    exact hnot (mem_of_thr_lt G F' hμ2b.le h)
  have hIj0 : ∫ x in μ0..μ2, G.g j0 x ≤ I j0 :=
    intervalIntegral.integral_mono_interval hj0a hμ2a.le (hj0b.trans (le_max_right _ _))
      (Eventually.of_forall fun x => G.g_nonneg j0 x) (G.g_integrable j0).intervalIntegrable
  have hCj0 : C0 ≤ G.prior j0 * I j0 := mul_le_mul_of_nonneg_left hIj0 (G.prior_nonneg j0)
  have hsingle : G.prior j0 * I j0 ≤ ∑ l, G.prior l * I l :=
    Finset.single_le_sum (fun l _ => mul_nonneg (G.prior_nonneg l) (hI0 l)) (Finset.mem_univ j0)
  have hsumpos : 0 < ∑ l, G.prior l * I l := by linarith
  have hv'lt := h4 (typeLaw_pos_iff_sum G S I hslice hsumpos hI0)
  rw [hpf, div_lt_iff₀ hsumpos] at hv'lt
  have hcont : ∑ l, (G.θ l - v) * (G.prior l * I l) ≤ -(η * C0) := by
    have e : ∑ l, (G.θ l - v) * (G.prior l * I l) =
        ∑ l, G.θ l * (G.prior l * I l) - v * ∑ l, G.prior l * I l := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    have h1 : η * C0 ≤ η * ∑ l, G.prior l * I l :=
      mul_le_mul_of_nonneg_left (hCj0.trans hsingle) hη0.le
    have h2 : v' * ∑ l, G.prior l * I l = v * ∑ l, G.prior l * I l - η * ∑ l, G.prior l * I l := by
      rw [hv', hv]; ring
    linarith
  -- the finite masses
  set E := 3 * ρ * Mg + τ + 2 * (Fintype.card D : ℝ) * Real.exp (-(δ ^ 2 * N / 4)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hE3 : E < 3 * τ := by
    have : 3 * ρ * Mg < τ := by
      rw [hρ]
      have h1 : 0 < Mg + 1 := by linarith
      rw [show 3 * (τ / (3 * (Mg + 1))) * Mg = τ * (Mg / (Mg + 1)) by field_simp]
      have : Mg / (Mg + 1) < 1 := (div_lt_one h1).mpr (by linarith)
      nlinarith
    linarith
  set X : Fin J → ℝ := fun k => ∑ c ∈ P, finWeight G (GN N) c k with hX
  have hfin : ∀ k, |X k - G.prior k * I k| ≤ G.prior k * E := by
    intro k
    obtain ⟨hu, hl⟩ := mass_bounds G hGNN k hδ0 hδ1 P hPsub (p := p k) (q := q k) (ρ := ρ)
      (fun c hc ht hz => by
        obtain ⟨hc', hcv, hcm⟩ := (hPmem c).mp hc
        exact U_out G hN1 (βN N) k hρ0 (hδρ k) F' hc' hcv hcm ht hz)
      (fun c hc ht hz h1 h2 =>
        (hPmem c).mpr ⟨hc, U_in G hN1 (βN N) k hρ0 (hδρ k) F' hF'0 hc ht hz h1 h2⟩)
    obtain ⟨hHu, hHl⟩ := H_bounds G k hMg0 (hMg k) (GN N) hGNN.1 N hρ0 hτ0.le (hint k)
      (p := p k) (q := q k)
    have hpk := G.prior_nonneg k
    have a1 := mul_le_mul_of_nonneg_left hHu hpk
    have a2 := mul_le_mul_of_nonneg_left hHl hpk
    have hIk : I k = ∫ x in p k..max (p k) (q k), G.g k x := rfl
    show |∑ c ∈ P, finWeight G (GN N) c k - G.prior k * I k| ≤ G.prior k * E
    rw [hIk, hE, abs_le]
    constructor
    · linarith
    · linarith
  have hfinsum : ∑ k, (G.θ k - v) * X k ≤ ∑ k, (G.θ k - v) * (G.prior k * I k) + B * E := by
    rw [hB, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    have h1 := hfin k
    have h2 : G.prior k * E ≤ E := mul_le_of_le_one_left hE0 (prior_le_one G k)
    have h3 : |(G.θ k - v) * (X k - G.prior k * I k)| ≤ |G.θ k - v| * E := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
    have h4 := le_abs_self ((G.θ k - v) * (X k - G.prior k * I k))
    have e : (G.θ k - v) * (X k - G.prior k * I k) =
        (G.θ k - v) * X k - (G.θ k - v) * (G.prior k * I k) := by ring
    linarith
  have hBE : B * E ≤ B * (3 * τ) := mul_le_mul_of_nonneg_left hE3.le hB0
  have hτB : 3 * B * τ < η * C0 := by
    have h1 : τ * (4 * (B + 1)) = η * C0 := by
      rw [hτ]; field_simp
    have h2 : τ * (4 * (B + 1)) - 3 * B * τ = τ * (B + 4) := by ring
    have h3 : 0 < τ * (B + 4) := by positivity
    linarith
  have hnegX : ∑ k, (G.θ k - v) * X k < 0 := by linarith
  -- identify with the finite pool
  have hid : ∑ c ∈ P, ∑ j, finWeight G (GN N) c j * G.θ j - v * ∑ c ∈ P, finPrior G (GN N) c =
      ∑ k, (G.θ k - v) * X k := by
    unfold finPrior
    simp only [hX]
    simp_rw [Finset.mul_sum]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
  linarith
