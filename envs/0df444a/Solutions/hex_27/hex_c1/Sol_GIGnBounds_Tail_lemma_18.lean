-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:27:29.053858+00:00
-- url     : https://prove2.me/submissions/355ac30e-c295-431d-937b-90ed4d32b547

import Mathlib

open MeasureTheory

namespace GIGnBounds.Tail

namespace LS18Aux


/-- sum over `[a, b)` -/
noncomputable def S {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.Ico a b, X l ω

lemma S_split {Ω : Type*} (X : ℕ → Ω → ℝ) (a m b : ℕ) (h1 : a ≤ m) (h2 : m ≤ b) (ω : Ω) :
    S X a b ω = S X a m ω + S X m b ω := by
  unfold S
  rw [Finset.sum_Ico_consecutive _ h1 h2]

/-- event that some partial sum on the segment starting at `i` of length `len` is large -/
def E {Ω : Type*} (X : ℕ → Ω → ℝ) (i len : ℕ) (lam : ℝ) : Set Ω :=
  {ω | ∃ k, i < k ∧ k ≤ i + len ∧ lam ≤ |S X i k ω|}

lemma two_rpow_neg_le (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : (2:ℝ) ^ (-z) ≤ 1 - z / 2 := by
  have h := rpow_one_add_le_one_add_mul_self (s := -1/2) (by norm_num) hz0 hz1
  have : (1 + (-1/2 : ℝ)) ^ z = (2:ℝ) ^ (-z) := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
  rw [this] at h; linarith

lemma subset_step {Ω : Type*} (X : ℕ → Ω → ℝ)
    (i len : ℕ) (lam θ : ℝ) (_hθ0 : 0 < θ) (hθ1 : θ < 1) (hlam : 0 < lam) (hlen : 0 < len) :
    E X i len lam ⊆ E X i (len / 2) lam ∪ {ω | θ * lam ≤ |S X i (i + len / 2 + 1) ω|} ∪
      E X (i + len / 2 + 1) (len - 1 - len / 2) ((1 - θ) * lam) := by
  rintro ω ⟨k, hik, hkl, hk⟩
  by_cases h1 : k ≤ i + len / 2
  · exact Or.inl (Or.inl ⟨k, hik, h1, hk⟩)
  by_cases h2 : k = i + len / 2 + 1
  · subst h2
    exact Or.inl (Or.inr (le_trans (by nlinarith) hk))
  have h3 : i + len / 2 + 1 < k := by omega
  rw [S_split X i (i + len / 2 + 1) k (by omega) h3.le] at hk
  by_cases h4 : θ * lam ≤ |S X i (i + len / 2 + 1) ω|
  · exact Or.inl (Or.inr h4)
  · right
    refine ⟨k, h3, by omega, ?_⟩
    have := abs_add_le (S X i (i + len / 2 + 1) ω) (S X (i + len / 2 + 1) k ω)
    push Not at h4
    nlinarith


lemma consts (γ ν : ℝ) (hγ : 1 < γ) (hνγ : γ ≤ ν) :
    let θ := 1 - (2:ℝ) ^ (-((γ - 1) / ν))
    let K := (2:ℝ) ^ γ * (2 * (ν + 1) / (γ - 1)) ^ (ν + 1)
    0 < θ ∧ θ < 1 ∧ (1 - θ) ^ (-ν) = (2:ℝ) ^ (γ - 1) ∧ θ ^ (-ν) ≤ K * (1 / 2 - (2:ℝ) ^ (-γ)) := by
  intro θ K
  have hν : 0 < ν := by linarith
  have hz0 : 0 < (γ - 1) / ν := div_pos (by linarith) hν
  have hz1 : (γ - 1) / ν ≤ 1 := by rw [div_le_one hν]; linarith
  have hθlb : (γ - 1) / ν / 2 ≤ θ := by
    have := two_rpow_neg_le _ hz0.le hz1; simp only [θ]; linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθlb
  have hθ1 : θ < 1 := by simp only [θ]; have : 0 < (2:ℝ) ^ (-((γ - 1) / ν)) := by positivity
                         linarith
  refine ⟨hθ0, hθ1, ?_, ?_⟩
  · simp only [θ, sub_sub_cancel]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; field_simp
  · -- θ^{-ν} ≤ (2ν/(γ-1))^ν
    have h1 : θ ^ (-ν) ≤ ((γ - 1) / ν / 2) ^ (-ν) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hθlb (by linarith)
    have h2 : ((γ - 1) / ν / 2) ^ (-ν) = (2 * ν / (γ - 1)) ^ ν := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
      congr 1; field_simp
    set D := 2 * (ν + 1) / (γ - 1) with hD
    have hD1 : 1 ≤ D := by rw [hD, le_div_iff₀ (by linarith)]; linarith
    have h3 : (2 * ν / (γ - 1)) ^ ν ≤ D ^ ν :=
      Real.rpow_le_rpow (by positivity) (by rw [hD]; gcongr; linarith) hν.le
    -- 2^{γ-1} - 1 ≥ (γ-1)/2
    have h4 : (γ - 1) / 2 ≤ (2:ℝ) ^ (γ - 1) - 1 := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have := Real.add_one_le_exp (Real.log 2 * (γ - 1))
      have := Real.log_two_gt_d9
      nlinarith
    have h5 : K * (1 / 2 - (2:ℝ) ^ (-γ)) = D ^ (ν + 1) * ((2:ℝ) ^ (γ - 1) - 1) := by
      simp only [K]
      rw [Real.rpow_neg (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]
      have : (0:ℝ) < 2 ^ γ := by positivity
      field_simp
      ring
    have h6 : D ^ (ν + 1) = D ^ ν * D := Real.rpow_add_one (by positivity) ν
    rw [h5, h6]
    have h7 : D * ((2:ℝ) ^ (γ - 1) - 1) ≥ 1 := by
      calc D * ((2:ℝ) ^ (γ - 1) - 1) ≥ D * ((γ - 1) / 2) := by gcongr
        _ = ν + 1 := by rw [hD]; field_simp; rw [div_self (by linarith)]
        _ ≥ 1 := by linarith
    have hDν : 0 ≤ D ^ ν := by positivity
    calc θ ^ (-ν) ≤ D ^ ν := by linarith
      _ ≤ D ^ ν * (D * ((2:ℝ) ^ (γ - 1) - 1)) := by nlinarith
      _ = D ^ ν * D * ((2:ℝ) ^ (γ - 1) - 1) := by ring


lemma induct {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (L : ℕ) (X : ℕ → Ω → ℝ) (γ ν C : ℝ) (hγ : 1 < γ) (hνγ : γ ≤ ν) (hC : 0 < C)
    (h : ∀ x : ℝ, 0 < x → ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ L →
      P.real {ω | x ≤ |∑ k ∈ Finset.Icc i j, X k ω|} ≤ (C * ((j : ℝ) - i + 1)) ^ γ * x ^ (-ν)) :
    ∀ len i : ℕ, 1 ≤ i → i + len ≤ L + 1 → ∀ lam : ℝ, 0 < lam →
      P.real (E X i len lam) ≤
        (2:ℝ) ^ γ * (2 * (ν + 1) / (γ - 1)) ^ (ν + 1) * (C * len) ^ γ * lam ^ (-ν) := by
  obtain ⟨hθ0, hθ1, hθν, hK⟩ := consts γ ν hγ hνγ
  set θ := 1 - (2:ℝ) ^ (-((γ - 1) / ν))
  set K := (2:ℝ) ^ γ * (2 * (ν + 1) / (γ - 1)) ^ (ν + 1)
  have hν : 0 < ν := by linarith
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
  intro i hi hiL lam hlam
  rcases Nat.eq_zero_or_pos len with h0 | hlen
  · subst h0
    have : E X i 0 lam = ∅ := by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, h1, h2, -⟩; omega
    rw [this]; simp only [measureReal_empty]
    positivity
  have hsub := subset_step X i len lam θ hθ0 hθ1 hlam hlen
  set l := len / 2 with hl
  set r := len - 1 - l with hr
  have hlt : l < len := by omega
  have hrt : r < len := by omega
  have b1 := ih l hlt i hi (by omega) lam hlam
  have b3 := ih r hrt (i + l + 1) (by omega) (by omega) ((1 - θ) * lam) (by nlinarith)
  have b2 : P.real {ω | θ * lam ≤ |S X i (i + l + 1) ω|} ≤
      (C * ((l : ℝ) + 1)) ^ γ * (θ * lam) ^ (-ν) := by
    have := h (θ * lam) (by positivity) i (i + l) hi (by omega) (by omega)
    have e : ∀ ω, S X i (i + l + 1) ω = ∑ k ∈ Finset.Icc i (i + l), X k ω := by
      intro ω; simp only [S]; rfl
    simp only [e]
    refine this.trans (le_of_eq ?_)
    push_cast; ring_nf
  have hu := (measureReal_mono (μ := P) hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  -- numeric bounds
  have hlr : (l : ℝ) ≤ len / 2 := by
    have : 2 * l ≤ len := by omega
    have : (2 * l : ℝ) ≤ len := by exact_mod_cast this
    linarith
  have hrr : (r : ℝ) ≤ len / 2 := by
    have : 2 * r ≤ len := by omega
    have : (2 * r : ℝ) ≤ len := by exact_mod_cast this
    linarith
  have hl1 : (l : ℝ) + 1 ≤ len := by exact_mod_cast hlt
  set A := (C * len) ^ γ with hA
  set B := lam ^ (-ν) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hhalf : (C * (len / 2 : ℝ)) ^ γ = A * (2:ℝ) ^ (-γ) := by
    rw [hA, mul_div_assoc', Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num)]
    ring
  have e1 : (C * l) ^ γ ≤ A * (2:ℝ) ^ (-γ) := by
    rw [← hhalf]; exact Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)
  have e3 : (C * r) ^ γ ≤ A * (2:ℝ) ^ (-γ) := by
    rw [← hhalf]; exact Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)
  have e2 : (C * ((l : ℝ) + 1)) ^ γ ≤ A := Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)
  have f2 : (θ * lam) ^ (-ν) = θ ^ (-ν) * B := Real.mul_rpow hθ0.le hlam.le
  have f3 : ((1 - θ) * lam) ^ (-ν) = (2:ℝ) ^ (γ - 1) * B := by
    rw [Real.mul_rpow (by linarith) hlam.le, hθν]
  have g : (2:ℝ) ^ (-γ) * (2:ℝ) ^ (γ - 1) = 1 / 2 := by
    rw [← Real.rpow_add (by norm_num), show -γ + (γ - 1) = (-1:ℝ) by ring, Real.rpow_neg_one]; norm_num
  have hK0 : 0 ≤ K := by positivity
  have hθν0 : 0 ≤ θ ^ (-ν) := by positivity
  have h2γ : 0 ≤ (2:ℝ) ^ (-γ) := by positivity
  have h2γ1 : 0 ≤ (2:ℝ) ^ (γ - 1) := by positivity
  calc P.real (E X i len lam) ≤ P.real (E X i l lam) + P.real {ω | θ * lam ≤ |S X i (i + l + 1) ω|} +
        P.real (E X (i + l + 1) r ((1 - θ) * lam)) := hu.trans (le_of_eq (by ring))
    _ ≤ K * (C * l) ^ γ * B + (C * ((l : ℝ) + 1)) ^ γ * (θ * lam) ^ (-ν) +
        K * (C * r) ^ γ * ((1 - θ) * lam) ^ (-ν) := by
          gcongr
    _ ≤ K * (A * (2:ℝ) ^ (-γ)) * B + A * (θ ^ (-ν) * B) +
        K * (A * (2:ℝ) ^ (-γ)) * ((2:ℝ) ^ (γ - 1) * B) := by
          rw [f2, f3]; gcongr
    _ = A * B * (K * (2:ℝ) ^ (-γ) + K * ((2:ℝ) ^ (-γ) * (2:ℝ) ^ (γ - 1)) + θ ^ (-ν)) := by ring
    _ ≤ A * B * K := by
          rw [g]; apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA0 hB0); nlinarith
    _ = K * A * B := by ring

end LS18Aux

end GIGnBounds.Tail

open GIGnBounds.Tail.LS18Aux in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L : ℕ) (X : ℕ → Ω → ℝ) (γ ν C : ℝ) (hγ : 1 < γ) (hνγ : γ ≤ ν) (hC : 0 < C)
    (h : ∀ x : ℝ, 0 < x → ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ L →
      P.real {ω | x ≤ |∑ k ∈ Finset.Icc i j, X k ω|} ≤ (C * ((j : ℝ) - i + 1)) ^ γ * x ^ (-ν))
    (x : ℝ) (hx : 0 < x) :
    P.real {ω | ∃ i ∈ Finset.Icc 1 L, x ≤ |∑ k ∈ Finset.Icc 1 i, X k ω|} ≤
      9 / 4 * 2 ^ γ * (2 * (ν + 1) / (γ - 1)) ^ (ν + 1) * (C * L) ^ γ * x ^ (-ν) := by
  have hb := induct P L X γ ν C hγ hνγ hC h L 1 le_rfl (by omega) x hx
  have hsub : {ω | ∃ i ∈ Finset.Icc 1 L, x ≤ |∑ k ∈ Finset.Icc 1 i, X k ω|} ⊆ E X 1 L x := by
    rintro ω ⟨i, hi, hx'⟩
    rw [Finset.mem_Icc] at hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    exact hx'
  have hK : 0 ≤ (2:ℝ) ^ γ * (2 * (ν + 1) / (γ - 1)) ^ (ν + 1) * (C * L) ^ γ * x ^ (-ν) := by
    have : 0 ≤ 2 * (ν + 1) / (γ - 1) := div_nonneg (by linarith) (by linarith)
    positivity
  calc _ ≤ P.real (E X 1 L x) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := hb
    _ ≤ 9 / 4 * ((2:ℝ) ^ γ * (2 * (ν + 1) / (γ - 1)) ^ (ν + 1) * (C * L) ^ γ * x ^ (-ν)) := by
        linarith
    _ = _ := by ring
