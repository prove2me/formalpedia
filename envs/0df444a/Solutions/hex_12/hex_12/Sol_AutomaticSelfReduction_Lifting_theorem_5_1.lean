-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:02:46.277063+00:00
-- url     : https://prove2.me/submissions/d921cf13-56a5-4a85-9267-a7b73e5c5b1c

import Theorems.hex_34.hex_03.Thm_AutomaticSelfReduction_Lifting_lemma_5_2_swap
import Theorems.hex_67.hex_82.Thm_AutomaticSelfReduction_Lifting_girth_swap
import Theorems.hex_d1.hex_c8.Thm_AutomaticSelfReduction_Lifting_algorithm_pad
import Theorems.hex_03.hex_33.Thm_AutomaticSelfReduction_Lifting_zero_round_valid
open MeasureTheory AutomaticSelfReduction.Lifting
namespace ASRMain
section
variable {L : Type} [Fintype L] [DecidableEq L]
lemma swap_normalized {Δ δ : ℕ} (P : Problem L Δ δ) (h : P.IsNormalized) : P.swap.IsNormalized :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
lemma swap_twoSep {Δ δ : ℕ} (P : Problem L Δ δ) (h : P.TwoSeparated) : P.swap.TwoSeparated :=
  ⟨h.2, h.1⟩
lemma swap_dom {Δ δ : ℕ} (P : Problem L Δ δ) (b : ℕ) (h : P.Dominant b) : P.swap.Dominant b :=
  ⟨h.2, h.1⟩
lemma girth_mono {n Δ δ : ℕ} (G : Instance n Δ δ) {g g' : ℝ} (h : G.GirthAtLeast g) (hg : g' ≤ g) :
    G.GirthAtLeast g' :=
  fun v c hc => hg.trans (h v c hc)
lemma distToSet_mem {C : Multiset L} {𝒞 : Set (Multiset L)} (h : C ∈ 𝒞) : distToSet C 𝒞 = 0 := by
  unfold distToSet
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨C, h, by simp [multisetDist]⟩
lemma map_univ_perm {α β : Type} [Fintype α] (e : α ≃ α) (f : α → β) :
    (Finset.univ.val.map fun k => f (e k)) = Finset.univ.val.map f := by
  have h1 : (Finset.univ.val.map fun k => f (e k)) = (Finset.univ.val.map e).map f := by
    rw [Multiset.map_map]; rfl
  have h2 : Finset.univ.val.map e = Finset.univ.val := by
    have := Finset.map_univ_equiv e
    rw [Finset.ext_iff] at this
    exact (Finset.map_val e.toEmbedding Finset.univ).symm.trans (congrArg Finset.val (Finset.map_univ_equiv e))
  rw [h1, h2]
lemma whiteValid_zero {S : Type} [MeasurableSpace S] (μ : Measure S) {Δ δ T : ℕ}
    (P : Problem L Δ δ) (A : Algorithm S L Δ δ T) (hA : A.WhiteValid P) {n : ℕ}
    (G : Instance n Δ δ) : expWhiteError P μ A G = 0 := by
  unfold expWhiteError
  have : ∀ ω, whiteError P G (output A G ω) = 0 := by
    intro ω
    unfold whiteError
    apply Finset.sum_eq_zero
    intro w _
    apply distToSet_mem
    unfold whiteConf output
    rw [map_univ_perm (ω.2.1 w).1.perm.symm
      (fun i => A.rule ω.1 ((states G ω T).1 w) i)]
    exact hA _ _
  simp [this]
lemma output_eq_expError {S : Type} [MeasurableSpace S] (μ : Measure S) {Δ δ T T' : ℕ}
    (P : Problem L Δ δ) (A : Algorithm S L Δ δ T) (A' : Algorithm S L Δ δ T') {n : ℕ}
    (G : Instance n Δ δ) (h : ∀ ω, output A' G ω = output A G ω) :
    expError P μ A' G = expError P μ A G ∧ expWhiteError P μ A' G = expWhiteError P μ A G := by
  unfold expError expWhiteError
  refine ⟨?_, ?_⟩ <;> simp only [h]
variable {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
lemma step2 {Δ δ : ℕ} (P : Problem L Δ δ) (hN : P.IsNormalized) (h2 : P.TwoSeparated) (b : ℕ)
    (hb : P.Dominant b) (n t : ℕ) (𝒢 : Set (Instance n Δ δ))
    (hg : ∀ G ∈ 𝒢, G.GirthAtLeast (2 * t + 7)) (A : Algorithm S L Δ δ (t + 2))
    (hA : ∀ G ∈ 𝒢, expWhiteError P μ A G = 0) :
    ∃ A'' : Algorithm S L Δ δ t, A''.WhiteValid P ∧
      ∀ G ∈ 𝒢, expError P μ A'' G ≤ (16 * (1 + (b : ENNReal))) ^ 2 * expError P μ A G := by
  obtain ⟨A1, hv1, he1⟩ := lemma_5_2_swap P hN h2 b hb μ n (t + 1) 𝒢
    (fun G hG => girth_mono G (hg G hG) (by push_cast; linarith)) A hA
  obtain ⟨A2, hv2, he2⟩ := lemma_5_2_swap P.swap (swap_normalized P hN) (swap_twoSep P h2) b
    (swap_dom P b hb) μ n t (Instance.swap '' 𝒢)
    (by
      rintro _ ⟨G, hG, rfl⟩
      exact girth_swap G _ (girth_mono G (hg G hG) (by linarith)))
    A1
    (by
      rintro _ ⟨G, hG, rfl⟩
      exact whiteValid_zero μ P.swap A1 hv1 G.swap)
  refine ⟨A2, hv2, fun G hG => ?_⟩
  have h1 := he1 G hG
  have h2' := he2 G.swap ⟨G, hG, rfl⟩
  calc expError P μ A2 G = expError P.swap.swap μ A2 G.swap.swap := rfl
    _ ≤ 16 * (1 + (b : ENNReal)) * expError P.swap μ A1 G.swap := h2'
    _ ≤ 16 * (1 + (b : ENNReal)) * (16 * (1 + (b : ENNReal)) * expError P μ A G) :=
        mul_le_mul_right h1 _
    _ = (16 * (1 + (b : ENNReal))) ^ 2 * expError P μ A G := by ring
lemma iterate {Δ δ : ℕ} (P : Problem L Δ δ) (hN : P.IsNormalized) (h2 : P.TwoSeparated) (b : ℕ)
    (hb : P.Dominant b) (n : ℕ) (𝒢 : Set (Instance n Δ δ)) :
    ∀ (k : ℕ) (A : Algorithm S L Δ δ (2 * k)),
      (∀ G ∈ 𝒢, G.GirthAtLeast (4 * k + 3)) →
      (∀ G ∈ 𝒢, expWhiteError P μ A G = 0) →
      ∃ A₀ : Algorithm S L Δ δ 0, A₀.WhiteValid P ∧
        ∀ G ∈ 𝒢, expError P μ A₀ G ≤ (16 * (1 + (b : ENNReal))) ^ (2 * k) * expError P μ A G := by
  intro k
  induction k with
  | zero =>
    intro A _ hA
    obtain ⟨A₀, hv, he⟩ := zero_round_valid μ P hN.1 A
    refine ⟨A₀, hv, fun G hG => ?_⟩
    rw [he G (hA G hG)]
    simp
  | succ k ih =>
    intro A hg hA
    obtain ⟨A'', hv, he⟩ := step2 μ P hN h2 b hb n (2 * k) 𝒢
      (fun G hG => girth_mono G (hg G hG) (by push_cast; linarith)) A hA
    obtain ⟨A₀, hv0, he0⟩ := ih A''
      (fun G hG => girth_mono G (hg G hG) (by push_cast; linarith))
      (fun G hG => whiteValid_zero μ P A'' hv G)
    refine ⟨A₀, hv0, fun G hG => ?_⟩
    calc expError P μ A₀ G ≤ (16 * (1 + (b : ENNReal))) ^ (2 * k) * expError P μ A'' G := he0 G hG
      _ ≤ (16 * (1 + (b : ENNReal))) ^ (2 * k) *
            ((16 * (1 + (b : ENNReal))) ^ 2 * expError P μ A G) := mul_le_mul_right (he G hG) _
      _ = (16 * (1 + (b : ENNReal))) ^ (2 * (k + 1)) * expError P μ A G := by ring
lemma iterate' {Δ δ : ℕ} (P : Problem L Δ δ) (hN : P.IsNormalized) (h2 : P.TwoSeparated) (b : ℕ)
    (hb : P.Dominant b) (n : ℕ) (𝒢 : Set (Instance n Δ δ)) (T : ℕ) (A : Algorithm S L Δ δ T)
    (k : ℕ) (hk : T = 2 * k)
    (hg : ∀ G ∈ 𝒢, G.GirthAtLeast (4 * k + 3))
    (hA : ∀ G ∈ 𝒢, expWhiteError P μ A G = 0) :
    ∃ A₀ : Algorithm S L Δ δ 0, A₀.WhiteValid P ∧
      ∀ G ∈ 𝒢, expError P μ A₀ G ≤ (16 * (1 + (b : ENNReal))) ^ (2 * k) * expError P μ A G := by
  subst hk
  exact iterate μ P hN h2 b hb n 𝒢 k A hg hA
end
lemma key_pow (b : ℕ) (k : ℕ) : (16 * (1 + (b : ℝ))) ^ (2 * k) ≤ (2 + (b : ℝ)) ^ (10 * k) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : 16 * (1 + (b : ℝ)) ≤ (2 + (b : ℝ)) ^ 5 := by
    have h2 : (16 : ℝ) ≤ (2 + (b : ℝ)) ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ (2 + (b : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      norm_num at this ⊢; linarith
    have h3 : (0 : ℝ) ≤ (2 + (b : ℝ)) ^ 4 := by positivity
    calc 16 * (1 + (b : ℝ)) ≤ (2 + (b : ℝ)) ^ 4 * (2 + b) := by nlinarith
      _ = (2 + (b : ℝ)) ^ 5 := by ring
  calc (16 * (1 + (b : ℝ))) ^ (2 * k) ≤ ((2 + (b : ℝ)) ^ 5) ^ (2 * k) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = (2 + (b : ℝ)) ^ (10 * k) := by rw [← pow_mul]; ring_nf
end ASRMain
open ASRMain in
theorem solution :
    ∀ c : ℝ, 0 < c → ∃ c' : ℝ, 0 < c' ∧
      ∀ (L : Type) [Fintype L] [DecidableEq L] (Δ δ : ℕ) (P : Problem L Δ δ) (b : ℕ),
        P.IsNormalized → P.TwoSeparated → P.Dominant b → δ ≤ Δ →
        ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
          (n : ℕ) (𝒢 : Set (Instance n Δ δ)),
          (∀ G ∈ 𝒢, G.GirthAtLeast (c * Real.logb Δ n)) →
          ∀ ε₀ : ℝ, 0 < ε₀ →
            (∀ A₀ : Algorithm S L Δ δ 0, A₀.WhiteValid P →
              ∃ G ∈ 𝒢, ENNReal.ofReal ε₀ ≤ expError P μ A₀ G) →
            ∀ (T : ℕ) (ε : ℝ), 0 ≤ ε → ∀ A : Algorithm S L Δ δ T,
              (∀ G ∈ 𝒢, expWhiteError P μ A G = 0 ∧ expError P μ A G ≤ ENNReal.ofReal ε) →
              c' * (if ε = 0 then Real.logb Δ n
                else min (Real.logb Δ n) (Real.logb (2 + b) (ε₀ / ε))) ≤ T := by
  intro c hc
  refine ⟨min (c / 7) (1 / 10), by positivity, ?_⟩
  intro L _ _ Δ δ P b hN h2 hb _ S _ μ _ n 𝒢 hgirth ε₀ hε₀ h0 T ε hε A hA
  set X := (if ε = 0 then Real.logb Δ n
                else min (Real.logb Δ n) (Real.logb (2 + b) (ε₀ / ε))) with hXdef
  set c' := min (c / 7) (1 / 10) with hc'
  have hc'pos : 0 < c' := by positivity
  by_contra hlt
  rw [not_le] at hlt
  have hXlog : X ≤ Real.logb Δ n := by
    rw [hXdef]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hXpos : 0 < X := by
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    by_contra hX; rw [not_lt] at hX
    have : c' * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc'pos.le hX
    linarith
  have hXeps : ε ≠ 0 → X ≤ Real.logb (2 + b) (ε₀ / ε) := by
    intro he; rw [hXdef, if_neg he]; exact min_le_right _ _
  have finish : ∀ (k : ℕ), k ≤ T → (k = 0 → T = 0) →
      (∃ A₀ : Algorithm S L Δ δ 0, A₀.WhiteValid P ∧
        ∀ G ∈ 𝒢, expError P μ A₀ G ≤ ENNReal.ofReal ((16 * (1 + (b : ℝ))) ^ (2 * k) * ε)) → False := by
    intro k hkT hk0 ⟨A₀, hv, he⟩
    obtain ⟨G, hG, hle⟩ := h0 A₀ hv
    have hK : 0 ≤ (16 * (1 + (b : ℝ))) ^ (2 * k) * ε := by positivity
    have h1 : ε₀ ≤ (16 * (1 + (b : ℝ))) ^ (2 * k) * ε :=
      (ENNReal.ofReal_le_ofReal_iff hK).1 (hle.trans (he G hG))
    by_cases hε0 : ε = 0
    · rw [hε0, mul_zero] at h1; linarith
    have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
    have hXe := hXeps hε0
    have hb2 : (1 : ℝ) < 2 + b := by have := Nat.cast_nonneg (α := ℝ) b; linarith
    have hT : (T : ℝ) < X / 10 := by
      calc (T : ℝ) < c' * X := hlt
        _ ≤ (1 / 10) * X := mul_le_mul_of_nonneg_right (min_le_right _ _) hXpos.le
        _ = X / 10 := by ring
    have h10 : (10 * k : ℝ) < Real.logb (2 + b) (ε₀ / ε) := by
      have : (k : ℝ) ≤ T := by exact_mod_cast hkT
      linarith
    have hpow : (2 + (b : ℝ)) ^ (10 * k) < ε₀ / ε := by
      have hq : 0 < ε₀ / ε := div_pos hε₀ hεpos
      have := (Real.lt_logb_iff_rpow_lt hb2 hq).1 h10
      rw [show (10 * (k : ℝ)) = ((10 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at this
      exact this
    have h2' : (16 * (1 + (b : ℝ))) ^ (2 * k) * ε ≤ (2 + (b : ℝ)) ^ (10 * k) * ε :=
      mul_le_mul_of_nonneg_right (key_pow b k) hε
    have h3 : (2 + (b : ℝ)) ^ (10 * k) * ε < ε₀ := by
      rw [lt_div_iff₀ hεpos] at hpow; exact hpow
    linarith
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · 
    subst hT0
    obtain ⟨A₀, hv, he⟩ := zero_round_valid μ P hN.1 A
    exact finish 0 le_rfl (fun _ => rfl) ⟨A₀, hv, fun G hG => by
      rw [he G (hA G hG).1]; simpa using (hA G hG).2⟩
  · 
    have hlogpos : 0 < Real.logb Δ n := lt_of_lt_of_le hXpos hXlog
    have hTlt : (7 * T : ℝ) < c * Real.logb Δ n := by
      have : (T : ℝ) < c / 7 * Real.logb Δ n := by
        calc (T : ℝ) < c' * X := hlt
          _ ≤ (c / 7) * X := mul_le_mul_of_nonneg_right (min_le_left _ _) hXpos.le
          _ ≤ (c / 7) * Real.logb Δ n := mul_le_mul_of_nonneg_left hXlog (by positivity)
      linarith
    obtain ⟨k, hk⟩ : ∃ k, T = 2 * k ∨ T + 1 = 2 * k := by
      rcases Nat.even_or_odd T with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m, Or.inl (by omega)⟩
      · exact ⟨m + 1, Or.inr (by omega)⟩
    have hkT : k ≤ T := by omega
    have hgk : ∀ G ∈ 𝒢, G.GirthAtLeast (4 * k + 3) := by
      intro G hG
      apply girth_mono G (hgirth G hG)
      have : (4 * k + 3 : ℝ) ≤ 7 * T := by
        have : 4 * k + 3 ≤ 7 * T := by omega
        exact_mod_cast this
      linarith
    have hbound : ∀ (T' : ℕ) (A' : Algorithm S L Δ δ T'), T' = 2 * k →
        (∀ G ∈ 𝒢, expWhiteError P μ A' G = 0 ∧ expError P μ A' G ≤ ENNReal.ofReal ε) → False := by
      intro T' A' hT' hA'
      obtain ⟨A₀, hv, he⟩ := iterate' μ P hN h2 b hb n 𝒢 T' A' k hT' hgk (fun G hG => (hA' G hG).1)
      refine finish k hkT (by omega) ⟨A₀, hv, fun G hG => ?_⟩
      calc expError P μ A₀ G ≤ (16 * (1 + (b : ENNReal))) ^ (2 * k) * expError P μ A' G := he G hG
        _ ≤ (16 * (1 + (b : ENNReal))) ^ (2 * k) * ENNReal.ofReal ε := mul_le_mul_right (hA' G hG).2 _
        _ = ENNReal.ofReal ((16 * (1 + (b : ℝ))) ^ (2 * k) * ε) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by norm_num) (by positivity)]
          simp
    rcases hk with hk | hk
    · exact hbound T A hk hA
    · obtain ⟨A', _, hout⟩ := algorithm_pad A
      refine hbound (T + 1) A' hk (fun G hG => ?_)
      have := output_eq_expError μ P A A' G (hout G)
      rw [this.1, this.2]; exact hA G hG
