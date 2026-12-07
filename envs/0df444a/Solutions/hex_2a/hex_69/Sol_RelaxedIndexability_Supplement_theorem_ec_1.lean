-- Prove2me | solution 1 for RelaxedIndexability.Supplement.theorem_ec_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:21:17.508384+00:00
-- url     : https://prove2.me/submissions/dfdc7fee-5555-4c0d-92a1-f9ba9e7d0222

import Mathlib
import Definitions.hex_7d.hex_cb.Def_RelaxedIndexability_crossTime
import Definitions.hex_8e.hex_d8.Def_RelaxedIndexability_Supplement_kStepReward
import Definitions.hex_4f.hex_43.Def_RelaxedIndexability_Supplement_crossingTable

open Matrix

open RelaxedIndexability
open RelaxedIndexability.Supplement

/-- **Theorem EC.1, corrected** (Liu, arXiv:2107.11939v4, Theorem EC.1, pp.ec13–ec17). Let `K = 3`
and `P` be irreducible and aperiodic. Fix beliefs `ω` and `ω*`, let `r* = ω* B′` and
`h(k) = ω P^k B′`. Then the first crossing time `L(ω, ω*)` satisfies

* (EC.46) (`InitialCases`);
* for every representation `h(k) = a₁ b₁^k + a₂ b₂^k + c`, `|b₁|, |b₂| < 1`: cases 1.1–1.22
  (`DiagonalizableCases`), and case 1.23: the same cases with the indices exchanged, one of 1.1–1.22
  applying either directly or after the exchange (`IsListed`);
* for every representation `h(k) = a b^k + c k b^(k−1) + d`, `|b| < 1`: cases 2.1–2.5
  (`JordanCases`);
* for every representation `h(k) = a′ A^k sin(kθ + b′) + c′` in the ranges of Lemma EC.1 with
  `a′ > 0`: cases 3.1–3.8 (`ComplexCases`); if `a′ = 0`, then `h` is constant and `L = 0` when
  `r* < c′`, while `L = ∞` when `c′ ≤ r*`.

**Formalization Note.** `crossTime P B ωstar ω` is `L(ω, ω*)`, threshold first. The printed
theorem is false in cases 1.3, 1.5, 1.12, 1.17 and 2.1; the statement here takes the values that
the proof gives. `a′ > 0` is where `d′ = (r* − c′)/a′` is defined; the `a′ = 0` branch restores
the constant sequence allowed by Lemma EC.1 but omitted from the printed table. -/
theorem solution (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin 3)) (hprim : P.IsPrimitive) (B : Fin 3 → ℝ)
    (ω : Fin 3 → ℝ) (hω : ω ∈ stdSimplex ℝ (Fin 3))
    (ωstar : Fin 3 → ℝ) (hωstar : ωstar ∈ stdSimplex ℝ (Fin 3)) :
    InitialCases (kStepReward P B ω) (ωstar ⬝ᵥ B) (crossTime P B ωstar ω) ∧
    (∀ a₁ b₁ a₂ b₂ c : ℝ, IsDiagonalizableForm (kStepReward P B ω) a₁ b₁ a₂ b₂ c →
      DiagonalizableCases (kStepReward P B ω) (ωstar ⬝ᵥ B) (crossTime P B ωstar ω)
          a₁ b₁ a₂ b₂ c ∧
      DiagonalizableCases (kStepReward P B ω) (ωstar ⬝ᵥ B) (crossTime P B ωstar ω)
          a₂ b₂ a₁ b₁ c ∧
      (IsListed a₁ b₁ a₂ b₂ ∨ IsListed a₂ b₂ a₁ b₁)) ∧
    (∀ a b c d : ℝ, IsJordanForm (kStepReward P B ω) a b c d →
      JordanCases (kStepReward P B ω) (ωstar ⬝ᵥ B) (crossTime P B ωstar ω) a b c d) ∧
    (∀ a' A θ b' c' : ℝ, IsComplexForm (kStepReward P B ω) a' A θ b' c' →
      (0 < a' →
        ComplexCases (kStepReward P B ω) (ωstar ⬝ᵥ B) (crossTime P B ωstar ω)
            a' A θ b' c') ∧
      (a' = 0 →
        ((ωstar ⬝ᵥ B) < c' → crossTime P B ωstar ω = 0) ∧
        (c' ≤ (ωstar ⬝ᵥ B) → crossTime P B ωstar ω = ⊤))) := by
          have hL : ∀ n : ℕ, (ωstar ⬝ᵥ B) < kStepReward P B ω n → (∀ j < n, kStepReward P B ω j ≤ (ωstar ⬝ᵥ B)) → crossTime P B ωstar ω = n := by
            intro n hn hj
            have hex : ∃ k : ℕ, ωstar ⬝ᵥ B < (ω ᵥ* P ^ k) ⬝ᵥ B := ⟨n, hn⟩
            unfold crossTime
            rw [dif_pos hex]
            congr 1
            apply le_antisymm
            · exact Nat.find_min' hex hn
            · by_contra hc
              exact absurd (Nat.find_spec hex) (not_lt.mpr (hj _ (lt_of_not_ge hc)))
          have hT : (∀ k, kStepReward P B ω k ≤ (ωstar ⬝ᵥ B)) → crossTime P B ωstar ω = ⊤ := by
            intro hk
            unfold crossTime
            rw [dif_neg]
            rintro ⟨k, hk'⟩
            exact absurd hk' (not_lt.mpr (hk k))
          generalize crossTime P B ωstar ω = L at *
          generalize kStepReward P B ω = h at *
          generalize ωstar ⬝ᵥ B = r at *
          clear hP hprim hω hωstar
          have hDiag : ∀ a₁ b₁ a₂ b₂ c : ℝ, IsDiagonalizableForm h a₁ b₁ a₂ b₂ c →
              DiagonalizableCases h r L a₁ b₁ a₂ b₂ c := by
            intro a₁ b₁ a₂ b₂ c hf
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro heq _ hbpos hs
              have aux : ∀ (s b : ℝ) (m : ℕ), 0 < b → b < 1 → s < 0 → (∀ k, m ≤ k → h k = s * b ^ k + c) →
                  (∀ k < m, h k ≤ r) → r < c → s * b ^ m + c ≤ r →
                  EqInt L (⌊Real.logb b ((c - r) / -s)⌋ + 1) := by
                intro s b m hb hb1 hs hform hlt hrc hm
                have hs' : 0 < -s := neg_pos.2 hs
                have hxpos : 0 < (c - r) / -s := div_pos (sub_pos.2 hrc) hs'
                have hxs : (c - r) / -s * -s = c - r := div_mul_cancel₀ _ hs'.ne'
                have hbt : b ^ Real.logb b ((c - r) / -s) = (c - r) / -s := Real.rpow_logb hb hb1.ne hxpos
                generalize (c - r) / -s = x at hxpos hxs hbt ⊢
                generalize Real.logb b x = t at hbt ⊢
                have hiff : ∀ n : ℕ, r < s * b ^ n + c ↔ t < n := fun n => by
                  rw [← Real.rpow_lt_rpow_left_iff_of_base_lt_one hb hb1 (y := (n : ℝ)) (z := t),
                    Real.rpow_natCast, hbt, ← mul_lt_mul_iff_of_pos_right hs' (b := b ^ n) (c := x), hxs]
                  constructor <;> intro H <;> linarith
                have hmt : (m : ℝ) ≤ t := not_lt.1 fun H => absurd hm (not_le.2 ((hiff m).2 H))
                have hfl : (m : ℤ) ≤ ⌊t⌋ := Int.le_floor.2 (by rw [Int.cast_natCast]; exact hmt)
                obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ ⌊t⌋ + 1 by omega)
                refine ⟨n, hL n ?_ ?_, hn.symm⟩
                · have hN : m ≤ n := by omega
                  rw [hform _ hN, hiff]
                  have e : (n : ℝ) = (⌊t⌋ : ℝ) + 1 := by
                    rw [← Int.cast_natCast, ← hn, Int.cast_add, Int.cast_one]
                  rw [e]; exact Int.lt_floor_add_one t
                · intro j hj
                  by_cases hjm : j < m
                  · exact hlt j hjm
                  · rw [hform j (not_lt.1 hjm)]
                    have hj' : (j : ℤ) ≤ ⌊t⌋ := by omega
                    have hjt : ((j : ℤ) : ℝ) ≤ t := Int.le_floor.1 hj'
                    rw [Int.cast_natCast] at hjt
                    exact not_lt.1 fun H => absurd ((hiff j).1 H) (not_lt.2 hjt)
              obtain ⟨hb1a, -, hk⟩ := hf
              have hb1 : b₁ < 1 := (abs_lt.1 hb1a).2
              have hform : ∀ k, h k = (a₁ + a₂) * b₁ ^ k + c := by intro k; rw [hk k, ← heq, add_mul]
              constructor
              · rintro ⟨h0, hrc⟩
                refine aux (a₁ + a₂) b₁ 0 hbpos hb1 hs (fun k _ => hform k) (fun k hk => absurd hk (Nat.not_lt_zero _)) hrc ?_
                rw [← hform 0]; exact h0
              · intro hcr
                apply hT
                intro k
                rw [hform k]
                linarith [mul_neg_of_neg_of_pos hs (pow_pos hbpos k)]
            · intro heq hb0 hcase hmax
              have G2 : ∀ (a b : ℝ) (m : ℕ), b ^ 2 ≤ 1 → a * b ^ m + c ≤ r → a * b ^ (m + 1) + c ≤ r →
                  (0 ≤ a * b ^ m ∨ 0 ≤ a * b ^ (m + 1)) → ∀ k, m ≤ k → a * b ^ k + c ≤ r := by
                intro a b m hb h0 h1 hpos k hk
                have hc : c ≤ r := by
                  rcases hpos with hp | hp
                  · exact le_trans (le_add_of_nonneg_left hp) h0
                  · exact le_trans (le_add_of_nonneg_left hp) h1
                have key : ∀ X : ℝ, X + c ≤ r → ∀ j : ℕ, X * (b ^ 2) ^ j + c ≤ r := by
                  intro X hX j
                  have hq0 : 0 ≤ (b ^ 2) ^ j := pow_nonneg (sq_nonneg b) j
                  rcases le_or_gt 0 X with hX0 | hX0
                  · exact (add_le_add_left (mul_le_of_le_one_right hX0 (pow_le_one₀ (n := j) (sq_nonneg b) hb)) c).trans hX
                  · exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hX0.le hq0)).trans hc
                obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
                rcases Nat.even_or_odd' d with ⟨j, rfl | rfl⟩
                · rw [pow_add, pow_mul, ← mul_assoc]; exact key _ h0 j
                · rw [Nat.add_comm (2 * j) 1, ← Nat.add_assoc, pow_add _ (m + 1), pow_mul, ← mul_assoc]
                  exact key _ h1 j
              obtain ⟨hb1a, -, hk⟩ := hf
              have hform : ∀ k, h k = (a₁ + a₂) * b₁ ^ k + c := by intro k; rw [hk k, ← heq, add_mul]
              have h0 : (a₁ + a₂) * b₁ ^ 0 + c ≤ r := by rw [← hform]; exact le_trans (le_max_left _ _) hmax
              have h1 : (a₁ + a₂) * b₁ ^ (0 + 1) + c ≤ r := by
                rw [← hform]; exact le_trans (le_max_right _ _) hmax
              have hb2 : b₁ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (le_of_lt (by assumption))
              apply hT
              intro k
              rw [hform]
              apply G2 (a₁ + a₂) b₁ 0 hb2 h0 h1 _ k (Nat.zero_le k)
              rcases hcase with hneg | hpos
              · rcases le_or_gt 0 (a₁ + a₂) with hs | hs
                · left; rw [pow_zero, mul_one]; exact hs
                · right; rw [zero_add, pow_one]; exact mul_nonneg_of_nonpos_of_nonpos hs.le hneg.le
              · left; rw [pow_zero, mul_one]; exact hpos
            · intro hab hb2pos ha2
              have aux : ∀ (s b : ℝ) (m : ℕ), 0 < b → b < 1 → s < 0 → (∀ k, m ≤ k → h k = s * b ^ k + c) →
                  (∀ k < m, h k ≤ r) → r < c → s * b ^ m + c ≤ r →
                  EqInt L (⌊Real.logb b ((c - r) / -s)⌋ + 1) := by
                intro s b m hb hb1 hs hform hlt hrc hm
                have hs' : 0 < -s := neg_pos.2 hs
                have hxpos : 0 < (c - r) / -s := div_pos (sub_pos.2 hrc) hs'
                have hxs : (c - r) / -s * -s = c - r := div_mul_cancel₀ _ hs'.ne'
                have hbt : b ^ Real.logb b ((c - r) / -s) = (c - r) / -s := Real.rpow_logb hb hb1.ne hxpos
                generalize (c - r) / -s = x at hxpos hxs hbt ⊢
                generalize Real.logb b x = t at hbt ⊢
                have hiff : ∀ n : ℕ, r < s * b ^ n + c ↔ t < n := fun n => by
                  rw [← Real.rpow_lt_rpow_left_iff_of_base_lt_one hb hb1 (y := (n : ℝ)) (z := t),
                    Real.rpow_natCast, hbt, ← mul_lt_mul_iff_of_pos_right hs' (b := b ^ n) (c := x), hxs]
                  constructor <;> intro H <;> linarith
                have hmt : (m : ℝ) ≤ t := not_lt.1 fun H => absurd hm (not_le.2 ((hiff m).2 H))
                have hfl : (m : ℤ) ≤ ⌊t⌋ := Int.le_floor.2 (by rw [Int.cast_natCast]; exact hmt)
                obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ ⌊t⌋ + 1 by omega)
                refine ⟨n, hL n ?_ ?_, hn.symm⟩
                · have hN : m ≤ n := by omega
                  rw [hform _ hN, hiff]
                  have e : (n : ℝ) = (⌊t⌋ : ℝ) + 1 := by
                    rw [← Int.cast_natCast, ← hn, Int.cast_add, Int.cast_one]
                  rw [e]; exact Int.lt_floor_add_one t
                · intro j hj
                  by_cases hjm : j < m
                  · exact hlt j hjm
                  · rw [hform j (not_lt.1 hjm)]
                    have hj' : (j : ℤ) ≤ ⌊t⌋ := by omega
                    have hjt : ((j : ℤ) : ℝ) ≤ t := Int.le_floor.1 hj'
                    rw [Int.cast_natCast] at hjt
                    exact not_lt.1 fun H => absurd ((hiff j).1 H) (not_lt.2 hjt)
              obtain ⟨-, hb2a, hk⟩ := hf
              have hb2 : b₂ < 1 := (abs_lt.1 hb2a).2
              have hform : ∀ k, 1 ≤ k → h k = a₂ * b₂ ^ k + c := by
                intro k hk1
                rw [hk k]
                obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
                have : a₁ * b₁ ^ (1 + j) = 0 := by rw [pow_add, pow_one, ← mul_assoc, hab, zero_mul]
                rw [this, zero_add]
              constructor
              · rintro ⟨hmax, hrc⟩
                refine aux a₂ b₂ 1 hb2pos hb2 ha2 hform (fun k hk => ?_) hrc ?_
                · have : k = 0 := by omega
                  subst this; exact le_trans (le_max_left _ _) hmax
                · rw [← hform 1 le_rfl]; exact le_trans (le_max_right _ _) hmax
              · intro hmax
                apply hT
                intro k
                rcases Nat.eq_zero_or_pos k with rfl | hk1
                · exact le_trans (le_max_left _ _) hmax
                · rw [hform k hk1]
                  linarith [mul_neg_of_neg_of_pos ha2 (pow_pos hb2pos k), le_trans (le_max_right _ _) hmax]
            · intro hab hcase hmax
              have G2 : ∀ (a b : ℝ) (m : ℕ), b ^ 2 ≤ 1 → a * b ^ m + c ≤ r → a * b ^ (m + 1) + c ≤ r →
                  (0 ≤ a * b ^ m ∨ 0 ≤ a * b ^ (m + 1)) → ∀ k, m ≤ k → a * b ^ k + c ≤ r := by
                intro a b m hb h0 h1 hpos k hk
                have hc : c ≤ r := by
                  rcases hpos with hp | hp
                  · exact le_trans (le_add_of_nonneg_left hp) h0
                  · exact le_trans (le_add_of_nonneg_left hp) h1
                have key : ∀ X : ℝ, X + c ≤ r → ∀ j : ℕ, X * (b ^ 2) ^ j + c ≤ r := by
                  intro X hX j
                  have hq0 : 0 ≤ (b ^ 2) ^ j := pow_nonneg (sq_nonneg b) j
                  rcases le_or_gt 0 X with hX0 | hX0
                  · exact (add_le_add_left (mul_le_of_le_one_right hX0 (pow_le_one₀ (n := j) (sq_nonneg b) hb)) c).trans hX
                  · exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hX0.le hq0)).trans hc
                obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
                rcases Nat.even_or_odd' d with ⟨j, rfl | rfl⟩
                · rw [pow_add, pow_mul, ← mul_assoc]; exact key _ h0 j
                · rw [Nat.add_comm (2 * j) 1, ← Nat.add_assoc, pow_add _ (m + 1), pow_mul, ← mul_assoc]
                  exact key _ h1 j
              obtain ⟨-, hb2a, hk⟩ := hf
              have hform : ∀ k, 1 ≤ k → h k = a₂ * b₂ ^ k + c := by
                intro k hk1
                rw [hk k]
                obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
                have : a₁ * b₁ ^ (1 + j) = 0 := by rw [pow_add, pow_one, ← mul_assoc, hab, zero_mul]
                rw [this, zero_add]
              have h1 : a₂ * b₂ ^ 1 + c ≤ r := by
                rw [← hform 1 le_rfl]; exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
              have h2 : a₂ * b₂ ^ (1 + 1) + c ≤ r := by
                rw [← hform 2 one_le_two]; exact le_trans (le_max_right _ _) hmax
              have hb2 : b₂ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (le_of_lt (by assumption))
              apply hT
              intro k
              rcases Nat.eq_zero_or_pos k with rfl | hk1
              · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
              · rw [hform k hk1]
                apply G2 a₂ b₂ 1 hb2 h1 h2 _ k hk1
                rcases hcase with hneg | hpos
                · rcases le_or_gt 0 (a₂ * b₂ ^ 1) with hs | hs
                  · left; exact hs
                  · right
                    have e : a₂ * b₂ ^ (1 + 1) = (a₂ * b₂ ^ 1) * b₂ := by rw [pow_succ, ← mul_assoc]
                    rw [e]; exact mul_nonneg_of_nonpos_of_nonpos hs.le hneg
                · right; exact mul_nonneg hpos (Even.pow_nonneg ⟨1, rfl⟩ _)
            · intro hab hb2pos ha2
              have aux : ∀ (s b : ℝ) (m : ℕ), 0 < b → b < 1 → s < 0 → (∀ k, m ≤ k → h k = s * b ^ k + c) →
                  (∀ k < m, h k ≤ r) → r < c → s * b ^ m + c ≤ r →
                  EqInt L (⌊Real.logb b ((c - r) / -s)⌋ + 1) := by
                intro s b m hb hb1 hs hform hlt hrc hm
                have hs' : 0 < -s := neg_pos.2 hs
                have hxpos : 0 < (c - r) / -s := div_pos (sub_pos.2 hrc) hs'
                have hxs : (c - r) / -s * -s = c - r := div_mul_cancel₀ _ hs'.ne'
                have hbt : b ^ Real.logb b ((c - r) / -s) = (c - r) / -s := Real.rpow_logb hb hb1.ne hxpos
                generalize (c - r) / -s = x at hxpos hxs hbt ⊢
                generalize Real.logb b x = t at hbt ⊢
                have hiff : ∀ n : ℕ, r < s * b ^ n + c ↔ t < n := fun n => by
                  rw [← Real.rpow_lt_rpow_left_iff_of_base_lt_one hb hb1 (y := (n : ℝ)) (z := t),
                    Real.rpow_natCast, hbt, ← mul_lt_mul_iff_of_pos_right hs' (b := b ^ n) (c := x), hxs]
                  constructor <;> intro H <;> linarith
                have hmt : (m : ℝ) ≤ t := not_lt.1 fun H => absurd hm (not_le.2 ((hiff m).2 H))
                have hfl : (m : ℤ) ≤ ⌊t⌋ := Int.le_floor.2 (by rw [Int.cast_natCast]; exact hmt)
                obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ ⌊t⌋ + 1 by omega)
                refine ⟨n, hL n ?_ ?_, hn.symm⟩
                · have hN : m ≤ n := by omega
                  rw [hform _ hN, hiff]
                  have e : (n : ℝ) = (⌊t⌋ : ℝ) + 1 := by
                    rw [← Int.cast_natCast, ← hn, Int.cast_add, Int.cast_one]
                  rw [e]; exact Int.lt_floor_add_one t
                · intro j hj
                  by_cases hjm : j < m
                  · exact hlt j hjm
                  · rw [hform j (not_lt.1 hjm)]
                    have hj' : (j : ℤ) ≤ ⌊t⌋ := by omega
                    have hjt : ((j : ℤ) : ℝ) ≤ t := Int.le_floor.1 hj'
                    rw [Int.cast_natCast] at hjt
                    exact not_lt.1 fun H => absurd ((hiff j).1 H) (not_lt.2 hjt)
              obtain ⟨hb2a, -, hk⟩ := hf
              have hb2 : b₁ < 1 := (abs_lt.1 hb2a).2
              have hform : ∀ k, 1 ≤ k → h k = a₁ * b₁ ^ k + c := by
                intro k hk1
                rw [hk k, add_comm (a₁ * _)]
                obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
                have : a₂ * b₂ ^ (1 + j) = 0 := by rw [pow_add, pow_one, ← mul_assoc, hab, zero_mul]
                rw [this, zero_add]
              constructor
              · rintro ⟨hmax, hrc⟩
                refine aux a₁ b₁ 1 hb2pos hb2 ha2 hform (fun k hk => ?_) hrc ?_
                · have : k = 0 := by omega
                  subst this; exact le_trans (le_max_left _ _) hmax
                · rw [← hform 1 le_rfl]; exact le_trans (le_max_right _ _) hmax
              · intro hmax
                apply hT
                intro k
                rcases Nat.eq_zero_or_pos k with rfl | hk1
                · exact le_trans (le_max_left _ _) hmax
                · rw [hform k hk1]
                  linarith [mul_neg_of_neg_of_pos ha2 (pow_pos hb2pos k), le_trans (le_max_right _ _) hmax]
            · intro hab hcase hmax
              have G2 : ∀ (a b : ℝ) (m : ℕ), b ^ 2 ≤ 1 → a * b ^ m + c ≤ r → a * b ^ (m + 1) + c ≤ r →
                  (0 ≤ a * b ^ m ∨ 0 ≤ a * b ^ (m + 1)) → ∀ k, m ≤ k → a * b ^ k + c ≤ r := by
                intro a b m hb h0 h1 hpos k hk
                have hc : c ≤ r := by
                  rcases hpos with hp | hp
                  · exact le_trans (le_add_of_nonneg_left hp) h0
                  · exact le_trans (le_add_of_nonneg_left hp) h1
                have key : ∀ X : ℝ, X + c ≤ r → ∀ j : ℕ, X * (b ^ 2) ^ j + c ≤ r := by
                  intro X hX j
                  have hq0 : 0 ≤ (b ^ 2) ^ j := pow_nonneg (sq_nonneg b) j
                  rcases le_or_gt 0 X with hX0 | hX0
                  · exact (add_le_add_left (mul_le_of_le_one_right hX0 (pow_le_one₀ (n := j) (sq_nonneg b) hb)) c).trans hX
                  · exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hX0.le hq0)).trans hc
                obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
                rcases Nat.even_or_odd' d with ⟨j, rfl | rfl⟩
                · rw [pow_add, pow_mul, ← mul_assoc]; exact key _ h0 j
                · rw [Nat.add_comm (2 * j) 1, ← Nat.add_assoc, pow_add _ (m + 1), pow_mul, ← mul_assoc]
                  exact key _ h1 j
              obtain ⟨hb2a, -, hk⟩ := hf
              have hform : ∀ k, 1 ≤ k → h k = a₁ * b₁ ^ k + c := by
                intro k hk1
                rw [hk k, add_comm (a₁ * _)]
                obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
                have : a₂ * b₂ ^ (1 + j) = 0 := by rw [pow_add, pow_one, ← mul_assoc, hab, zero_mul]
                rw [this, zero_add]
              have h1 : a₁ * b₁ ^ 1 + c ≤ r := by
                rw [← hform 1 le_rfl]; exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
              have h2 : a₁ * b₁ ^ (1 + 1) + c ≤ r := by
                rw [← hform 2 one_le_two]; exact le_trans (le_max_right _ _) hmax
              have hb2 : b₁ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (le_of_lt (by assumption))
              apply hT
              intro k
              rcases Nat.eq_zero_or_pos k with rfl | hk1
              · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
              · rw [hform k hk1]
                apply G2 a₁ b₁ 1 hb2 h1 h2 _ k hk1
                rcases hcase with hneg | hpos
                · rcases le_or_gt 0 (a₁ * b₁ ^ 1) with hs | hs
                  · left; exact hs
                  · right
                    have e : a₁ * b₁ ^ (1 + 1) = (a₁ * b₁ ^ 1) * b₁ := by rw [pow_succ, ← mul_assoc]
                    rw [e]; exact mul_nonneg_of_nonpos_of_nonpos hs.le hneg
                · right; exact mul_nonneg hpos (Even.pow_nonneg ⟨1, rfl⟩ _)
            · intro ha1 ha2 hb1 hb2 h0 _
              obtain ⟨hb1a, hb2a, hk⟩ := hf
              have h0' := hk 0
              simp only [pow_zero, mul_one] at h0'
              apply hT
              intro k
              rw [hk k]
              have e1 : a₁ * b₁ ^ k ≤ a₁ := mul_le_of_le_one_right ha1.le (pow_le_one₀ hb1.le (abs_lt.1 hb1a).2.le)
              have e2 : a₂ * b₂ ^ k ≤ a₂ := mul_le_of_le_one_right ha2.le (pow_le_one₀ hb2.le (abs_lt.1 hb2a).2.le)
              linarith
            · intro ha1 ha2 hb21 hb2
              obtain ⟨hb1abs, hb2abs, hk⟩ := hf
              have hb1 : b₁ < 1 := (abs_lt.mp hb1abs).2
              have hb2' : b₂ < 1 := (abs_lt.mp hb2abs).2
              have hb1pos : 0 < b₁ := lt_trans hb2 hb21
              have hX : 0 < -(a₁ * (1 - b₁)) := by
                exact neg_pos.mpr (mul_neg_of_neg_of_pos ha1 (sub_pos.2 hb1))
              have hzpos : 0 < zZero a₁ b₁ a₂ b₂ := by
                rw [zZero, neg_pos]
                apply div_neg_of_pos_of_neg
                · exact mul_pos ha2 (sub_pos.2 hb2')
                · exact mul_neg_of_neg_of_pos ha1 (sub_pos.2 hb1)
              have hz' : zZero a₁ b₁ a₂ b₂ * (-(a₁ * (1 - b₁))) = a₂ * (1 - b₂) := by
                rw [zZero]
                have : a₁ * (1 - b₁) ≠ 0 := by intro h0; rw [h0] at hX; simp at hX
                rw [neg_mul_neg, div_mul_cancel₀ _ this]
              have hstep : ∀ j : ℕ, (b₁ / b₂) ^ j ≤ zZero a₁ b₁ a₂ b₂ → h (j+1) ≤ h j := by
                intro j hj
                rw [div_pow, div_le_iff₀ (pow_pos hb2 j)] at hj
                have h1 := mul_le_mul_of_nonneg_right hj hX.le
                have e : zZero a₁ b₁ a₂ b₂ * b₂ ^ j * (-(a₁ * (1 - b₁))) = a₂ * (1 - b₂) * b₂ ^ j := by
                  rw [mul_right_comm, hz']
                rw [e] at h1
                rw [hk, hk, pow_succ, pow_succ]
                linarith only [h1]
              have hdec : ∀ n : ℕ, (∀ j < n, h (j+1) ≤ h j) → h n ≤ h 0 := by
                intro n
                induction n with
                | zero => intro _; exact le_rfl
                | succ m ih =>
                  intro hj
                  exact le_trans (hj m (Nat.lt_succ_self m)) (ih fun j hj' => hj j (Nat.lt_succ_of_lt hj'))
              have hq : 1 < b₁ / b₂ := by rw [one_lt_div hb2]; exact hb21
              refine ⟨?_, ?_⟩
              · rintro ⟨h0r, hrc⟩
                have hex : ∃ k, r < h k := by
                  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (show 0 < (c - r) / -a₁ by
                    exact div_pos (sub_pos.2 hrc) (neg_pos.2 ha1)) hb1
                  refine ⟨k, ?_⟩
                  rw [lt_div_iff₀ (neg_pos.2 ha1)] at hk'
                  rw [hk]
                  have := mul_pos ha2 (pow_pos hb2 k)
                  linarith only [this, hk']
                have hLn : L = (Nat.find hex : ℕ) :=
                  hL _ (Nat.find_spec hex) (fun j hj => le_of_not_gt (Nat.find_min hex hj))
                refine ⟨Nat.find hex, hLn, ⟨?_, Nat.find_spec hex⟩, fun m hm => Nat.find_min' hex hm.2⟩
                by_contra hcon
                push_neg at hcon
                have hn0 : Nat.find hex ≠ 0 := by
                  intro h0
                  have := Nat.find_spec hex
                  rw [h0] at this
                  exact absurd this (not_lt.2 h0r)
                have hn1 : (Nat.find hex : ℤ) ≤ ⌈Real.logb (b₁ / b₂) (zZero a₁ b₁ a₂ b₂)⌉ := by
                  rcases le_max_iff.mp hcon with h' | h'
                  · exact h'
                  · exfalso; omega
                rw [Int.le_ceil_iff] at hn1
                have hle : h (Nat.find hex) ≤ h 0 := by
                  apply hdec
                  intro j hj
                  apply hstep
                  have hjt : (j : ℝ) < Real.logb (b₁ / b₂) (zZero a₁ b₁ a₂ b₂) := by
                    have : (j : ℝ) + 1 ≤ (Nat.find hex : ℝ) := by exact_mod_cast hj
                    push_cast at hn1
                    linarith only [this, hn1]
                  have := Real.rpow_lt_rpow_of_exponent_lt hq hjt
                  rw [Real.rpow_natCast, Real.rpow_logb (div_pos hb1pos hb2) hq.ne' hzpos] at this
                  exact this.le
                have := Nat.find_spec hex
                exact absurd this (not_lt.2 (le_trans hle h0r))
              · intro hmax
                apply hT
                intro k
                have h0r : h 0 ≤ r := le_trans (le_max_left _ _) hmax
                have hcr : c ≤ r := le_trans (le_max_right _ _) hmax
                have e0 := hk 0
                simp only [pow_zero, mul_one] at e0
                have hqk : 1 ≤ (b₁ / b₂) ^ k := one_le_pow₀ hq.le
                have hb2k : 0 < b₂ ^ k := pow_pos hb2 k
                have hb2k1 : b₂ ^ k ≤ 1 := pow_le_one₀ hb2.le hb2'.le
                have e : b₁ ^ k = b₂ ^ k * (b₁ / b₂) ^ k := by
                  rw [← mul_pow, mul_div_cancel₀ _ hb2.ne']
                rw [hk, e]
                by_cases hX2 : a₂ + a₁ * (b₁ / b₂) ^ k ≤ 0
                · have := mul_le_mul_of_nonneg_left hX2 hb2k.le
                  linarith only [this, hcr]
                · push_neg at hX2
                  have h1 := mul_le_of_le_one_left hX2.le hb2k1
                  have h2 := mul_le_mul_of_nonpos_left hqk ha1.le
                  linarith only [h1, h2, e0, h0r]
            · intro ha1 ha2 hb12 hb1
              obtain ⟨hb1abs, hb2abs, hk⟩ := hf
              have hb1' : b₁ < 1 := lt_of_le_of_lt (le_abs_self b₁) hb1abs
              have hb2' : b₂ < 1 := lt_of_le_of_lt (le_abs_self b₂) hb2abs
              have hb2 : 0 < b₂ := lt_trans hb1 hb12
              have s1 : (0:ℝ) < 1 - b₁ := sub_pos.mpr hb1'
              have s2 : (0:ℝ) < 1 - b₂ := sub_pos.mpr hb2'
              have hY : a₁ * (1 - b₁) < 0 := mul_neg_of_neg_of_pos ha1 s1
              have hX : 0 < -(a₁ * (1 - b₁)) := neg_pos.mpr hY
              have hzpos : 0 < zZero a₁ b₁ a₂ b₂ :=
                neg_pos.mpr (div_neg_of_pos_of_neg (mul_pos ha2 s2) hY)
              have hz' : zZero a₁ b₁ a₂ b₂ * (-(a₁ * (1 - b₁))) = a₂ * (1 - b₂) := by
                rw [zZero, neg_mul_neg, div_mul_cancel₀ _ hY.ne]
              have hD : ∀ j : ℕ, h (j+1) - h j = -(a₁ * (1 - b₁)) * b₁ ^ j - a₂ * (1 - b₂) * b₂ ^ j := by
                intro j; rw [hk, hk, pow_succ, pow_succ]; ring
              have hE : ∀ j : ℕ, -(a₁ * (1 - b₁)) * (zZero a₁ b₁ a₂ b₂ * b₂ ^ j) = a₂ * (1 - b₂) * b₂ ^ j := by
                intro j; rw [← mul_assoc, mul_comm (-(a₁ * (1 - b₁))), hz']
              have hstep : ∀ j : ℕ, (b₁ / b₂) ^ j ≤ zZero a₁ b₁ a₂ b₂ → h (j+1) ≤ h j := by
                intro j hj
                rw [div_pow, div_le_iff₀ (pow_pos hb2 j)] at hj
                have h1 := mul_le_mul_of_nonneg_left hj hX.le
                rw [hE] at h1
                have := hD j
                rw [← sub_nonpos, this]
                exact sub_nonpos.mpr h1
              have hstep' : ∀ j : ℕ, zZero a₁ b₁ a₂ b₂ ≤ (b₁ / b₂) ^ j → h j ≤ h (j+1) := by
                intro j hj
                rw [div_pow, le_div_iff₀ (pow_pos hb2 j)] at hj
                have h1 := mul_le_mul_of_nonneg_left hj hX.le
                rw [hE] at h1
                have := hD j
                rw [← sub_nonneg, this]
                exact sub_nonneg.mpr h1
              have hdec : ∀ n : ℕ, (∀ j < n, h (j+1) ≤ h j) → h n ≤ h 0 := by
                intro n
                induction n with
                | zero => intro _; exact le_rfl
                | succ m ih =>
                  intro hj
                  exact le_trans (hj m (Nat.lt_succ_self m)) (ih fun j hj' => hj j (Nat.lt_succ_of_lt hj'))
              have hdec2 : ∀ N d : ℕ, (∀ j ≥ N, h (j+1) ≤ h j) → h (N + d) ≤ h N := by
                intro N d hj
                induction d with
                | zero => exact le_rfl
                | succ m ih => exact le_trans (hj (N + m) (Nat.le_add_right N m)) ih
              have hinc : ∀ N : ℕ, (∀ j < N, h j ≤ h (j+1)) → ∀ k ≤ N, h k ≤ h N := by
                intro N hj k hkN
                obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkN
                clear hkN
                induction d with
                | zero => exact le_rfl
                | succ m ih =>
                  refine le_trans (ih fun j hj' => hj j (by omega)) ?_
                  exact hj (k + m) (by omega)
              have hq0 : 0 < b₁ / b₂ := div_pos hb1 hb2
              have hq1 : b₁ / b₂ < 1 := by rw [div_lt_one hb2]; exact hb12
              refine ⟨?_, ?_⟩
              · rintro ⟨hz1, hrN, h0r⟩
                have hex : ∃ k, r < h k := ⟨_, hrN⟩
                classical
                have hLn : L = (Nat.find hex : ℕ) :=
                  hL _ (Nat.find_spec hex) (fun j hj => le_of_not_gt (Nat.find_min hex hj))
                have hn0 : Nat.find hex ≠ 0 := by
                  intro h0
                  have := Nat.find_spec hex
                  rw [h0] at this
                  exact absurd this (not_lt.mpr h0r)
                have hm : 0 ≤ ⌊Real.logb (b₁ / b₂) (zZero a₁ b₁ a₂ b₂)⌋ + 1 := by
                  by_contra hneg
                  rw [Int.toNat_of_nonpos (not_le.mp hneg).le] at hrN
                  exact absurd hrN (not_lt.mpr h0r)
                refine ⟨Nat.find hex, hLn, ⟨Nat.pos_of_ne_zero hn0, ?_, Nat.find_spec hex⟩,
                  fun m hm => Nat.find_min' hex hm.2.2⟩
                have := Nat.find_min' hex hrN
                have h2 : ((Nat.find hex : ℕ) : ℤ) ≤
                    ((⌊Real.logb (b₁ / b₂) (zZero a₁ b₁ a₂ b₂)⌋ + 1).toNat : ℤ) := Int.ofNat_le.mpr this
                rwa [Int.toNat_of_nonneg hm] at h2
              · rintro (⟨hz1, h0r⟩ | ⟨hz1, hNr⟩)
                · apply hT
                  intro k
                  refine le_trans (hdec k fun j _ => hstep j ?_) h0r
                  exact le_trans (pow_le_one₀ hq0.le hq1.le) hz1
                · apply hT
                  set t := Real.logb (b₁ / b₂) (zZero a₁ b₁ a₂ b₂) with ht
                  set N := (⌊t⌋ + 1).toNat with hN
                  have hqt : (b₁ / b₂) ^ t = zZero a₁ b₁ a₂ b₂ :=
                    Real.rpow_logb hq0 (ne_of_lt hq1) hzpos
                  have hA : ∀ j < N, h j ≤ h (j+1) := by
                    intro j hj
                    apply hstep'
                    rw [hN, Int.lt_toNat] at hj
                    have hj2 : (j : ℤ) ≤ ⌊t⌋ := Int.lt_add_one_iff.mp hj
                    rw [Int.le_floor, Int.cast_natCast] at hj2
                    have := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hj2
                    rwa [hqt, Real.rpow_natCast] at this
                  have hB : ∀ j ≥ N, h (j+1) ≤ h j := by
                    intro j hj
                    apply hstep
                    have hj2 : ⌊t⌋ + 1 ≤ (j : ℤ) :=
                      le_trans (Int.self_le_toNat _) (by rw [← hN]; exact Int.ofNat_le.mpr hj)
                    have hj3 : t ≤ (j : ℝ) := by
                      have h5 := (Int.lt_floor_add_one t).le
                      have h6 : ((⌊t⌋ + 1 : ℤ) : ℝ) ≤ ((j : ℤ) : ℝ) := Int.cast_le.mpr hj2
                      rw [Int.cast_add, Int.cast_one, Int.cast_natCast] at h6
                      exact h5.trans h6
                    have := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hj3
                    rwa [hqt, Real.rpow_natCast] at this
                  intro k
                  refine le_trans ?_ hNr
                  rcases le_or_gt k N with hkN | hkN
                  · exact hinc N hA k hkN
                  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkN.le
                    exact hdec2 N d hB
            · intro hb1 ha1 ha2 hb2 h0
              obtain ⟨hb1a, hb2a, hk⟩ := hf
              apply hT
              intro k
              have e0 := hk 0
              simp at e0
              rw [hk k]
              have p1 : b₁ ^ k ≤ 1 := le_trans (le_abs_self _) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb1a.le)
              have p2 : b₂ ^ k ≤ 1 := le_trans (le_abs_self _) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb2a.le)
              nlinarith
            · intro ha1 hb1 ha2 hb2 h01
              obtain ⟨hb1a, hb2a, hk⟩ := hf
              apply hT
              intro k
              have h1r := le_trans (le_max_right _ _) h01
              rcases Nat.eq_zero_or_pos k with rfl | hkp
              · exact le_trans (le_max_left _ _) h01
              have e1 := hk 1
              rw [pow_one, pow_one] at e1
              rw [hk k]
              have hb1l : -1 < b₁ := (abs_lt.mp hb1a).1
              have hb2l : b₂ < 1 := (abs_lt.mp hb2a).2
              have q2 : b₂ ^ k ≤ b₂ := pow_le_of_le_one hb2.le hb2l.le hkp.ne'
              have q1 : |b₁| ^ k ≤ |b₁| := pow_le_of_le_one (abs_nonneg _) hb1a.le hkp.ne'
              have q1' : b₁ ^ k ≥ b₁ := by
                have := neg_abs_le (b₁ ^ k)
                rw [abs_pow, abs_of_neg hb1] at this
                rw [abs_of_neg hb1] at q1
                linarith
              have r1 : a₁ * b₁ ^ k ≤ a₁ * b₁ := mul_le_mul_of_nonpos_left q1' ha1.le
              have r2 : a₂ * b₂ ^ k ≤ a₂ * b₂ := mul_le_mul_of_nonneg_left q2 ha2.le
              linarith
            · intro ha2 hb1 ha1 hb2 hlt
              obtain ⟨hb1a, hb2a, hk⟩ := hf
              obtain ⟨u, rfl⟩ : ∃ u, b₁ = -u := ⟨-b₁, by ring⟩
              have hu0 : 0 < u := neg_lt_zero.mp hb1
              have habs : |(-u)| = u := by rw [abs_neg, abs_of_pos hu0]
              rw [habs] at hlt hb1a ⊢
              have hb21 : b₂ < 1 := (abs_lt.mp hb2a).2
              have hu2 : u ^ 2 < 1 := pow_lt_one₀ hu0.le hb1a two_ne_zero
              have hb22 : b₂ ^ 2 < 1 := pow_lt_one₀ hb2.le hb21 two_ne_zero
              have hA : 0 < a₁ * (1 - u ^ 2) := mul_pos ha1 (sub_pos.2 hu2)
              set z := zOne a₁ (-u) a₂ b₂ with hzdef
              have hz : z * (a₁ * (1 - u ^ 2)) = -a₂ * (1 - b₂ ^ 2) := by
                rw [hzdef]; unfold zOne; rw [neg_sq, neg_mul, div_mul_cancel₀ _ hA.ne', neg_mul]
              have hz0 : 0 < z := by
                have : 0 < z * (a₁ * (1 - u ^ 2)) := by rw [hz]; exact mul_pos (neg_pos.2 ha2) (sub_pos.2 hb22)
                exact pos_of_mul_pos_left this hA.le
              set q := u / b₂ with hqdef
              have hq1 : 1 < q := by rw [hqdef, one_lt_div hb2]; exact hlt
              have hqb : ∀ j : ℕ, q ^ j * b₂ ^ j = u ^ j := by
                intro j; rw [← mul_pow, hqdef, div_mul_cancel₀ _ hb2.ne']
              have hev : ∀ m : ℕ, h (2 * m) = a₁ * u ^ (2 * m) + a₂ * b₂ ^ (2 * m) + c := by
                intro m; rw [hk, Even.neg_pow ⟨m, two_mul m⟩]
              have hod : ∀ m : ℕ, h (2 * m + 1) = -(a₁ * u ^ (2 * m + 1)) + a₂ * b₂ ^ (2 * m + 1) + c := by
                intro m; rw [hk, Odd.neg_pow ⟨m, rfl⟩, mul_neg]
              have hstep : ∀ m : ℕ, h (2 * (m + 1)) - h (2 * m) =
                  b₂ ^ (2 * m) * (a₁ * (1 - u ^ 2)) * (z - q ^ (2 * m)) := by
                intro m
                rw [hev, hev]
                have := hqb (2 * m)
                linear_combination (-(b₂ ^ (2 * m))) * hz + (a₁ * (1 - u ^ 2)) * this
              have hup : ∀ m : ℕ, q ^ (2 * m) ≤ z → h (2 * m) ≤ h (2 * (m + 1)) := by
                intro m hm
                have : 0 ≤ b₂ ^ (2 * m) * (a₁ * (1 - u ^ 2)) * (z - q ^ (2 * m)) :=
                  mul_nonneg (mul_nonneg (pow_pos hb2 _).le hA.le) (sub_nonneg.mpr hm)
                rw [← hstep m] at this; exact sub_nonneg.mp this
              have hdown : ∀ m : ℕ, z < q ^ (2 * m) → h (2 * (m + 1)) < h (2 * m) := by
                intro m hm
                have : b₂ ^ (2 * m) * (a₁ * (1 - u ^ 2)) * (z - q ^ (2 * m)) < 0 :=
                  mul_neg_of_pos_of_neg (mul_pos (pow_pos hb2 _) hA) (sub_neg.mpr hm)
                rw [← hstep m] at this; exact sub_neg.mp this
              have hoe : ∀ m : ℕ, h (2 * m + 1) < h (2 * (m + 1)) := by
                intro m
                rw [hod, hev, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ u (2 * m + 1), pow_succ b₂ (2 * m + 1)]
                have p1 := mul_pos (mul_pos ha1 (pow_pos hu0 (2 * m + 1))) (show 0 < u + 1 by linarith only [hu0])
                have p2 := mul_pos (mul_pos (neg_pos.2 ha2) (pow_pos hb2 (2 * m + 1))) (sub_pos.2 hb21)
                linarith only [p1, p2]
              have peak : ∀ (g : ℕ → ℝ) (p : ℕ), (∀ m < p, g m ≤ g (m + 1)) →
                  (∀ m, p ≤ m → g (m + 1) ≤ g m) → ∀ m, g m ≤ g p := by
                intro g p hu hd
                have up : ∀ d m, m + d = p → g m ≤ g p := by
                  intro d
                  induction d with
                  | zero => intro m hm; rw [Nat.add_zero] at hm; subst hm; exact le_refl _
                  | succ d ih =>
                    intro m hm
                    exact (hu m (hm ▸ Nat.lt_add_of_pos_right d.succ_pos)).trans
                      (ih (m + 1) (by rw [← hm, Nat.add_right_comm, Nat.add_assoc]))
                have down : ∀ d, g (p + d) ≤ g p := by
                  intro d
                  induction d with
                  | zero => exact le_refl _
                  | succ d ih => exact (hd (p + d) (Nat.le_add_right p d)).trans ih
                intro m
                rcases le_total m p with hmp | hmp
                · exact up (p - m) m (Nat.add_sub_cancel' hmp)
                · have := down (m - p); rwa [Nat.add_sub_cancel' hmp] at this
              -- conclude ∀ k from a peak index p of the even subsequence with c < h (2p)
              have cover : ∀ p : ℕ, (∀ m, h (2 * m) ≤ h (2 * p)) → h (2 * p) ≤ r →
                  L = ⊤ := by
                intro p hp hr
                apply hT
                intro k
                obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
                · exact (hp m).trans hr
                · exact ((hoe m).trans_le ((hp (m + 1)).trans hr)).le
              have hqj_le : ∀ j : ℕ, (j : ℝ) ≤ Real.logb q z → q ^ j ≤ z := by
                intro j hj
                have := (Real.le_logb_iff_rpow_le hq1 hz0).mp hj
                rwa [Real.rpow_natCast] at this
              have hqj_lt : ∀ j : ℕ, Real.logb q z < (j : ℝ) → z < q ^ j := by
                intro j hj
                have := (Real.logb_lt_iff_lt_rpow hq1 hz0).mp hj
                rwa [Real.rpow_natCast] at this
              refine ⟨?_, ?_⟩
              · rintro ⟨hz1, hrN, h0r⟩
                have ex : ∃ k, r < h k := ⟨_, hrN⟩
                have ht0 : 0 ≤ Real.logb q z := Real.logb_nonneg hq1 hz1
                have hN : 0 ≤ evenFloor (Real.logb q z) := by
                  unfold evenFloor
                  have : 0 ≤ ⌊Real.logb q z / 2⌋ := Int.floor_nonneg.mpr (div_nonneg ht0 zero_le_two)
                  omega
                refine ⟨Nat.find ex, hL _ (Nat.find_spec ex) (fun j hj => le_of_not_gt (Nat.find_min ex hj)), ?_, ?_⟩
                · refine ⟨?_, ?_, Nat.find_spec ex⟩
                  · rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | h0
                    · have := Nat.find_spec ex; rw [h0] at this; exact absurd this (not_lt.2 h0r)
                    · exact h0
                  · have := Nat.find_min' ex hrN
                    omega
                · intro m hm; exact Nat.find_min' ex hm.2.2
              · rintro (⟨hz1, h0r⟩ | ⟨hz1, hNr⟩)
                · have hall : ∀ m : ℕ, z < q ^ (2 * m) := fun m =>
                    lt_of_lt_of_le hz1 (one_le_pow₀ hq1.le)
                  refine cover 0 ?_ (by rw [Nat.mul_zero]; exact h0r)
                  apply peak (fun m => h (2 * m)) 0
                  · intro m hm; omega
                  · intro m _; exact (hdown m (hall m)).le
                · set t := Real.logb q z with ht
                  have ht0 : 0 ≤ t := Real.logb_nonneg hq1 hz1
                  set M0 := ⌊t / 2⌋ with hM0
                  have hM0nn : 0 ≤ M0 := Int.floor_nonneg.mpr (div_nonneg ht0 zero_le_two)
                  have hM0le : (M0 : ℝ) ≤ t / 2 := Int.floor_le _
                  have hM0lt : t / 2 < (M0 : ℝ) + 1 := Int.lt_floor_add_one _
                  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = M0 := ⟨M0.toNat, Int.toNat_of_nonneg hM0nn⟩
                  have hMr : (M : ℝ) = (M0 : ℝ) := by rw [← hM]; rfl
                  have hNt : (evenFloor t + 2).toNat = 2 * (M + 1) := by
                    unfold evenFloor; rw [← hM0, ← hM]; omega
                  rw [hNt] at hNr
                  refine cover (M + 1) ?_ hNr
                  · apply peak (fun m => h (2 * m)) (M + 1)
                    · intro m hm
                      apply hup m (hqj_le _ ?_)
                      have : (m : ℝ) ≤ M := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hm)
                      rw [Nat.cast_mul, Nat.cast_two]; linarith only [this, hMr, hM0le]
                    · intro m hm
                      apply (hdown m (hqj_lt _ ?_)).le
                      have : ((M + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hm
                      rw [Nat.cast_add, Nat.cast_one] at this
                      rw [Nat.cast_mul, Nat.cast_two]; linarith only [this, hMr, hM0lt]
            · intro ha2 hb1 ha1 hb2 hlt
              obtain ⟨hb1a, hb2a, hk⟩ := hf
              obtain ⟨u, rfl⟩ : ∃ u, b₁ = -u := ⟨-b₁, (neg_neg b₁).symm⟩
              have hu0 : 0 < u := neg_neg_iff_pos.mp hb1
              have habs : |(-u)| = u := by rw [abs_neg, abs_of_pos hu0]
              rw [habs] at hlt hb1a ⊢
              have hb21 : b₂ < 1 := (le_abs_self b₂).trans_lt hb2a
              have hu2 : u ^ 2 < 1 := pow_lt_one₀ hu0.le hb1a two_ne_zero
              have hb22 : b₂ ^ 2 < 1 := pow_lt_one₀ hb2.le hb21 two_ne_zero
              have hA : 0 < a₁ * (1 - u ^ 2) := mul_pos ha1 (sub_pos.mpr hu2)
              have hna2 : 0 < -a₂ := neg_pos.mpr ha2
              generalize hzdef : zOne a₁ (-u) a₂ b₂ = z
              have hz : z * (a₁ * (1 - u ^ 2)) = -a₂ * (1 - b₂ ^ 2) := by
                rw [← hzdef]; unfold zOne; rw [neg_sq, neg_mul, div_mul_cancel₀ _ hA.ne', neg_mul]
              have hz0 : 0 < z :=
                pos_of_mul_pos_left (hz ▸ mul_pos hna2 (sub_pos.mpr hb22)) hA.le
              generalize hqdef : u / b₂ = q
              have hq0 : 0 < q := hqdef ▸ div_pos hu0 hb2
              have hq1 : q < 1 := hqdef ▸ (div_lt_one hb2).mpr hlt
              have hqb : ∀ j : ℕ, q ^ j * b₂ ^ j = u ^ j := by
                intro j; rw [← mul_pow, ← hqdef, div_mul_cancel₀ _ hb2.ne']
              have hev : ∀ m : ℕ, h (2 * m) = a₁ * u ^ (2 * m) + a₂ * b₂ ^ (2 * m) + c := by
                intro m; rw [hk, Even.neg_pow (even_two_mul m)]
              have hev2 : ∀ m : ℕ, h (2 * m + 2) = a₁ * u ^ (2 * m + 2) + a₂ * b₂ ^ (2 * m + 2) + c :=
                fun m => hev (m + 1)
              have hod : ∀ m : ℕ, h (2 * m + 1) = -(a₁ * u ^ (2 * m + 1)) + a₂ * b₂ ^ (2 * m + 1) + c := by
                intro m; rw [hk, Odd.neg_pow ⟨m, rfl⟩, mul_neg]
              have hstep : ∀ m : ℕ, h (2 * m + 2) - h (2 * m) =
                  b₂ ^ (2 * m) * (a₁ * (1 - u ^ 2)) * (z - q ^ (2 * m)) := by
                intro m
                rw [hev2, hev]
                have := hqb (2 * m)
                linear_combination (-(b₂ ^ (2 * m))) * hz + (a₁ * (1 - u ^ 2)) * this
              have hdown : ∀ m : ℕ, z < q ^ (2 * m) → h (2 * m + 2) < h (2 * m) := by
                intro m hm
                have e := hstep m
                have n : b₂ ^ (2 * m) * (a₁ * (1 - u ^ 2)) * (z - q ^ (2 * m)) < 0 :=
                  mul_neg_of_pos_of_neg (mul_pos (pow_pos hb2 _) hA) (sub_neg.mpr hm)
                linarith only [e, n]
              have hsq : u ^ 2 < b₂ ^ 2 := pow_lt_pow_left₀ hlt hu0.le two_ne_zero
              have hltc : ∀ m : ℕ, q ^ (2 * m) ≤ z → h (2 * m) < c := by
                intro m hm
                have e1 := hqb (2 * m)
                have h1 : b₂ ^ (2 * m) * (a₁ * (1 - u ^ 2)) * q ^ (2 * m) ≤ b₂ ^ (2 * m) * (a₁ * (1 - u ^ 2)) * z :=
                  mul_le_mul_of_nonneg_left hm (mul_pos (pow_pos hb2 _) hA).le
                have hp : 0 < a₁ * u ^ (2 * m) := mul_pos ha1 (pow_pos hu0 _)
                have key : (1 - b₂ ^ 2) * (a₁ * u ^ (2 * m) + a₂ * b₂ ^ (2 * m)) < 0 := by
                  linear_combination (exp := 1) h1 + (b₂ ^ (2 * m)) * hz - (a₁ * (1 - u ^ 2)) * e1 + mul_pos hp (sub_pos.2 hsq)
                have : a₁ * u ^ (2 * m) + a₂ * b₂ ^ (2 * m) < 0 := neg_of_mul_neg_right key (sub_pos.mpr hb22).le
                rw [hev]; linarith only [this]
              have hoddstep : ∀ m : ℕ, h (2 * m + 1) < h (2 * m + 2) := by
                intro m
                have e : h (2 * m + 2) - h (2 * m + 1) =
                    a₁ * u ^ (2 * m + 1) * (u + 1) + (-a₂) * b₂ ^ (2 * m + 1) * (1 - b₂) := by
                  rw [hev2, hod]; ring
                have p1 : 0 < a₁ * u ^ (2 * m + 1) * (u + 1) :=
                  mul_pos (mul_pos ha1 (pow_pos hu0 (2 * m + 1))) (add_pos hu0 one_pos)
                have p2 : 0 < (-a₂) * b₂ ^ (2 * m + 1) * (1 - b₂) :=
                  mul_pos (mul_pos hna2 (pow_pos hb2 (2 * m + 1))) (sub_pos.mpr hb21)
                linarith only [e, p1, p2]
              have dec : ∀ m : ℕ, (∀ i < m, z < q ^ (2 * i)) → h (2 * m) ≤ h 0 := by
                intro m
                induction m with
                | zero => intro _; exact le_rfl
                | succ m ih =>
                  intro hyp
                  have h1 := hdown m (hyp m (Nat.lt_succ_self m))
                  have h2 := ih (fun i hi => hyp i (Nat.lt_succ_of_lt hi))
                  exact (le_of_lt h1).trans h2
              have hqj_lt : ∀ j : ℕ, (j : ℝ) < Real.logb q z → z < q ^ j := by
                intro j hj
                have := (Real.lt_logb_iff_rpow_lt_of_base_lt_one hq0 hq1 hz0).mp hj
                rwa [Real.rpow_natCast] at this
              refine ⟨?_, ?_⟩
              · rintro ⟨h0r, hrc⟩
                have ex : ∃ k, r < h k := by
                  have hpos : (0:ℝ) < a₁ - a₂ := by linarith only [ha1, ha2]
                  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hrc) hpos) hb21
                  refine ⟨n, ?_⟩
                  have h1 : -(u ^ n) ≤ (-u) ^ n := by
                    have := neg_abs_le ((-u) ^ n); rwa [abs_pow, habs] at this
                  have h2 : u ^ n ≤ b₂ ^ n := pow_le_pow_left₀ hu0.le hlt.le n
                  have h3 := (lt_div_iff₀ hpos).mp hn
                  rw [hk]
                  linarith only [h3, mul_le_mul_of_nonneg_left h1 ha1.le, mul_le_mul_of_nonneg_left h2 ha1.le]
                have hn := Nat.find_spec ex
                have hmin : ∀ j < Nat.find ex, h j ≤ r := fun j hj => le_of_not_gt (Nat.find_min ex hj)
                have hmin' : ∀ m, r < h m → Nat.find ex ≤ m := fun m hm => Nat.find_min' ex hm
                generalize Nat.find ex = N at hn hmin hmin'
                refine ⟨N, hL _ hn hmin, ?_, ?_⟩
                · refine ⟨max_le ?_ ?_, hn⟩
                  · refine Int.ceil_le.mpr ?_
                    rw [Int.cast_natCast]
                    by_contra hc
                    have hc' : (N : ℝ) < Real.logb q z := lt_of_not_ge hc
                    have hz_lt : ∀ i : ℕ, 2 * i ≤ N → z < q ^ (2 * i) := fun i hi =>
                      hqj_lt _ (lt_of_le_of_lt (Nat.cast_le.mpr hi) hc')
                    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' N
                    · subst hm
                      have := dec m (fun i hi => hz_lt i (Nat.mul_le_mul_left 2 hi.le))
                      linarith only [this, hn, h0r]
                    · subst hm
                      have : h (2 * m + 2) ≤ h 0 := dec (m + 1) (fun i hi =>
                        hz_lt i ((Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp hi)).trans (Nat.le_succ _)))
                      linarith only [this, hn, h0r, hoddstep m]
                  · rcases Nat.eq_zero_or_pos N with h0 | h0
                    · subst h0; exact absurd hn (not_lt.mpr h0r)
                    · exact Nat.one_le_cast.mpr h0
                · intro m hm; exact hmin' m hm.2
              · intro hmax
                have h0r : h 0 ≤ r := le_trans (le_max_left _ _) hmax
                have hcr : c ≤ r := le_trans (le_max_right _ _) hmax
                have heven : ∀ m : ℕ, h (2 * m) ≤ r := by
                  intro m
                  rcases le_or_gt (q ^ (2 * m)) z with hq | hq
                  · linarith only [hltc m hq, hcr]
                  · refine le_trans (dec m (fun i hi => lt_of_lt_of_le hq ?_)) h0r
                    exact pow_le_pow_of_le_one hq0.le hq1.le (Nat.mul_le_mul_left 2 hi.le)
                apply hT
                intro k
                obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
                · exact heven m
                · have : h (2 * m + 2) ≤ r := heven (m + 1)
                  linarith only [hoddstep m, this]
            · intro ha2 hb1 ha1 hb2 hab
              have hb1e : b₁ = -b₂ := by rw [abs_of_neg hb1] at hab; linarith
              have hform : ∀ k, h k = (a₁ * (-1) ^ k + a₂) * b₂ ^ k + c := by
                intro k; rw [hf.2.2 k, hb1e, neg_pow]; ring
              have hb2le : b₂ < 1 := by rw [← hab]; exact hf.1
              refine ⟨fun ⟨h0r, hrc⟩ => ?_, fun hcr => hT (fun k => ?_)⟩
              · have htend : Filter.Tendsto h Filter.atTop (nhds c) := by
                  have e : h = fun k => a₁ * b₁ ^ k + a₂ * b₂ ^ k + c := funext hf.2.2
                  rw [e]
                  have t1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hf.1).const_mul a₁
                  have t2 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hf.2.1).const_mul a₂
                  have t3 := (t1.add t2).add_const c
                  rw [mul_zero, mul_zero, add_zero, zero_add] at t3
                  exact t3
                have ex : ∃ k, r < h k := (htend.eventually (lt_mem_nhds hrc)).exists
                classical
                have hn : Nat.find ex ≠ 0 := by
                  intro h0
                  have := Nat.find_spec ex
                  rw [h0] at this
                  exact absurd this (not_lt.mpr h0r)
                exact ⟨Nat.find ex, hL _ (Nat.find_spec ex) (fun j hj => le_of_not_gt (Nat.find_min ex hj)),
                  ⟨Nat.one_le_iff_ne_zero.mpr hn, Nat.find_spec ex⟩,
                  fun m hm => Nat.find_min' ex hm.2⟩
              · have h0r := le_trans (le_max_left _ _) hcr
                have hcr' := le_trans (le_max_right _ _) hcr
                have e0 := hform 0
                rw [pow_zero, pow_zero, mul_one, mul_one] at e0
                rw [hform k]
                have p0 := pow_pos hb2 k
                have p1 : b₂ ^ k ≤ 1 := pow_le_one₀ hb2.le hb2le.le
                rcases neg_one_pow_eq_or ℝ k with hpk | hpk <;> rw [hpk]
                · rw [mul_one]
                  rcases le_or_gt 0 (a₁ + a₂) with hs | hs
                  · have := mul_le_of_le_one_right hs p1
                    linarith
                  · have := mul_neg_of_neg_of_pos hs p0
                    linarith
                · have := mul_neg_of_neg_of_pos (show a₁ * -1 + a₂ < 0 by linarith) p0
                  linarith
            · intro hb1 hb2 ha1 ha2 h0
              obtain ⟨hb1a, hb2a, hk⟩ := hf
              apply hT
              intro k
              have e0 := hk 0
              simp at e0
              rw [hk k]
              have p1 : b₁ ^ k ≤ 1 := le_trans (le_abs_self _) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb1a.le)
              have p2 : b₂ ^ k ≤ 1 := le_trans (le_abs_self _) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb2a.le)
              nlinarith
            · intro hb1 hb2 ha1 ha2
              have hmin : ∀ S : Set ℕ, (∃ k, r < h k) → (∀ n, r < h n → (∀ j < n, h j ≤ r) → n ∈ S) →
                  (∀ k ∈ S, r < h k) → EqMin L S := by
                intro S ex h1 h2
                classical
                exact ⟨Nat.find ex, hL _ (Nat.find_spec ex) (fun j hj => le_of_not_gt (Nat.find_min ex hj)),
                  h1 _ (Nat.find_spec ex) (fun j hj => le_of_not_gt (Nat.find_min ex hj)),
                  fun m hm => Nat.find_min' ex (h2 m hm)⟩
              have hlim : ∀ c0 : ℝ, r < c0 → Filter.Tendsto h Filter.atTop (nhds c0) → ∃ k, r < h k := by
                intro c0 hrc ht
                exact (ht.eventually (lt_mem_nhds hrc)).exists
              have htend : Filter.Tendsto h Filter.atTop (nhds c) := by
                have e : h = fun k => a₁ * b₁ ^ k + a₂ * b₂ ^ k + c := funext hf.2.2
                rw [e]
                have t1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hf.1).const_mul a₁
                have t2 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hf.2.1).const_mul a₂
                have t3 := (t1.add t2).add_const c
                simpa using t3
              obtain ⟨hb1a, hb2a, hk⟩ := hf
              have hlt : ∀ k, h k < c := by
                intro k
                rw [hk k]
                have := pow_pos hb1 k
                have := pow_pos hb2 k
                nlinarith
              refine ⟨fun hrc => hmin _ (hlim c hrc htend) (fun n hn _ => ⟨Nat.zero_le _, hn⟩) (fun k hk => hk.2), fun hcr => hT (fun k => (hlt k).le.trans hcr)⟩
            · intro ha₁ ha₂ hb₁ hb₂ hb12
              obtain ⟨hb1a, hb2a, hk⟩ := hf
              have hb1sq : b₁ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one b₁).mpr hb1a
              have hb2sq : b₂ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one b₂).mpr hb2a
              rw [abs_of_neg hb₁] at hb12
              have hb12sq : b₂ ^ 2 < b₁ ^ 2 := by
                rw [← neg_sq b₁]; exact pow_lt_pow_left₀ hb12 hb₂.le two_ne_zero
              have hzdef : zTwo a₁ b₁ a₂ b₂ = a₂ * (b₂ ^ 2 - 1) / (a₁ * (b₁ ^ 2 - 1)) := rfl
              generalize hq : -b₁ / b₂ = q
              generalize hz : zTwo a₁ b₁ a₂ b₂ = z at hzdef
              have hD : 0 < a₁ * (b₁ ^ 2 - 1) := mul_pos_of_neg_of_neg ha₁ (sub_neg.mpr hb1sq)
              have hN : 0 < a₂ * (b₂ ^ 2 - 1) := mul_pos_of_neg_of_neg ha₂ (sub_neg.mpr hb2sq)
              have hzpos : 0 < z := by rw [hzdef]; exact div_pos hN hD
              have hq1 : 1 < q := by rw [← hq, lt_div_iff₀ hb₂, one_mul]; exact hb12
              have hq0 : 0 < q := zero_lt_one.trans hq1
              have hqk : ∀ k : ℕ, q ^ k = (-b₁) ^ k / b₂ ^ k := fun k => by rw [← hq, div_pow]
              have hcmp : ∀ k : ℕ, q ^ k ≤ z →
                  (-b₁) ^ k * (a₁ * (b₁ ^ 2 - 1)) ≤ a₂ * (b₂ ^ 2 - 1) * b₂ ^ k := by
                intro k hle; rw [hqk, hzdef, div_le_div_iff₀ (pow_pos hb₂ k) hD] at hle; exact hle
              have hcmp' : ∀ k : ℕ, z ≤ q ^ k →
                  a₂ * (b₂ ^ 2 - 1) * b₂ ^ k ≤ (-b₁) ^ k * (a₁ * (b₁ ^ 2 - 1)) := by
                intro k hle; rw [hqk, hzdef, div_le_div_iff₀ hD (pow_pos hb₂ k)] at hle; exact hle
              have hoddm : ∀ m : ℕ, h (2*m+1) = -a₁ * (-b₁) ^ (2*m+1) + a₂ * b₂ ^ (2*m+1) + c := by
                intro m; rw [hk, Odd.neg_pow ⟨m, rfl⟩]; ring
              have hoddm2 : ∀ m : ℕ, h (2*(m+1)+1) =
                  -a₁ * (-b₁) ^ (2*m+1) * b₁ ^ 2 + a₂ * b₂ ^ (2*m+1) * b₂ ^ 2 + c := by
                intro m
                rw [hk, show 2*(m+1)+1 = (2*m+1)+2 by ring, pow_add, pow_add, Odd.neg_pow ⟨m, rfl⟩]; ring
              have hupm : ∀ m : ℕ, q ^ (2*m+1) ≤ z → h (2*m+1) ≤ h (2*(m+1)+1) := by
                intro m hle; rw [hoddm m, hoddm2 m]; have := hcmp _ hle; linarith only [this]
              have hdownm : ∀ m : ℕ, z ≤ q ^ (2*m+1) → h (2*(m+1)+1) ≤ h (2*m+1) := by
                intro m hle; rw [hoddm m, hoddm2 m]; have := hcmp' _ hle; linarith only [this]
              have heven : ∀ k : ℕ, Even k → h k < c := by
                intro k hk'; rw [hk]
                have h1 := mul_neg_of_neg_of_pos ha₁ (hk'.pow_pos hb₁.ne)
                have h2 := mul_neg_of_neg_of_pos ha₂ (pow_pos hb₂ k)
                linarith only [h1, h2]
              have hoddc : ∀ m : ℕ, z ≤ q ^ (2*m+1) → c < h (2*m+1) := by
                intro m hle; rw [hoddm m]; have h0 := hcmp' _ hle
                have hvpos : 0 < -a₂ * b₂ ^ (2*m+1) := mul_pos (neg_pos.mpr ha₂) (pow_pos hb₂ _)
                have hP := mul_pos hvpos (sub_pos.mpr hb12sq)
                by_contra H; rw [not_lt] at H
                have h3 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H) (sub_nonneg.mpr hb1sq.le)
                linarith only [h0, hP, h3]
              have hpeak : ∀ m₀ : ℕ, (∀ m < m₀, q ^ (2*m+1) ≤ z) → z ≤ q ^ (2*m₀+1) →
                  ∀ k, h k ≤ h (2*m₀+1) := by
                intro m₀ hlo hhi
                have hc : c < h (2*m₀+1) := hoddc _ hhi
                have hlow : ∀ d m, m + d = m₀ → h (2*m+1) ≤ h (2*m₀+1) := by
                  intro d
                  induction d with
                  | zero => intro m hm; rw [Nat.add_zero] at hm; rw [hm]
                  | succ d ih =>
                    intro m hm
                    exact (hupm m (hlo m (by rw [← hm]; exact Nat.lt_add_of_pos_right (Nat.succ_pos d)))).trans
                      (ih (m+1) (by rw [← hm, Nat.add_assoc, Nat.add_comm 1 d]))
                have hhigh : ∀ m, m₀ ≤ m → h (2*m+1) ≤ h (2*m₀+1) := by
                  intro m hm
                  induction m, hm using Nat.le_induction with
                  | base => exact le_refl _
                  | succ m hm ih =>
                    exact (hdownm m (hhi.trans (pow_le_pow_right₀ hq1.le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 1)))).trans ih
                intro k
                rcases Nat.even_or_odd k with he | ho
                · exact (heven k he).le.trans hc.le
                · obtain ⟨m, rfl⟩ := ho
                  rcases le_total m m₀ with hm | hm
                  · exact hlow (m₀ - m) m (Nat.add_sub_cancel' hm)
                  · exact hhigh m hm
              refine ⟨fun ⟨_, hrN, h0⟩ => ?_, fun H => ?_⟩
              · have hex : ∃ k, r < h k := ⟨_, hrN⟩
                classical
                refine ⟨Nat.find hex, hL _ (Nat.find_spec hex) (fun j hj => le_of_not_gt (Nat.find_min hex hj)), ?_, ?_⟩
                · have hpos : 0 < Nat.find hex := by
                    rw [Nat.pos_iff_ne_zero]; intro h'; have := Nat.find_spec hex; rw [h'] at this
                    exact absurd this (not_lt.mpr h0)
                  have hle : Nat.find hex ≤ (oddFloor (Real.logb q z) + 2).toNat := Nat.find_min' hex hrN
                  refine ⟨hpos, ?_, Nat.find_spec hex⟩
                  omega
                · intro m hm; exact Nat.find_min' hex hm.2.2
              · apply hT
                rcases H with ⟨hzq, h1⟩ | ⟨hqz, hNr⟩
                · intro k
                  refine (hpeak 0 (fun m hm => absurd hm (Nat.not_lt_zero _)) ?_ k).trans h1
                  rw [Nat.mul_zero, Nat.zero_add, pow_one]; exact hzq
                · have ht1 : 1 < Real.logb q z := by
                    have := Real.logb_lt_logb hq1 hq0 hqz
                    rwa [Real.logb_self_eq_one hq1] at this
                  have hrt : q ^ (Real.logb q z) = z := Real.rpow_logb hq0 hq1.ne' hzpos
                  generalize Real.logb q z = t at ht1 hrt hNr
                  have hf0 : 0 ≤ ⌊(t - 1) / 2⌋ :=
                    Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr ht1.le) zero_le_two)
                  have hf1 : ((⌊(t - 1) / 2⌋ : ℤ) : ℝ) ≤ (t-1)/2 := Int.floor_le _
                  have hf2 : (t-1)/2 < ((⌊(t - 1) / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
                  have hNeq : (oddFloor t + 2).toNat = 2 * ((⌊(t - 1) / 2⌋).toNat + 1) + 1 := by
                    unfold oddFloor
                    omega
                  generalize ⌊(t - 1) / 2⌋ = f at hf0 hf1 hf2 hNeq
                  rw [hNeq] at hNr
                  have hfn : ((f.toNat : ℕ) : ℝ) = (f : ℝ) := by
                    have : ((f.toNat : ℕ) : ℤ) = f := Int.toNat_of_nonneg hf0
                    exact_mod_cast this
                  intro k
                  refine (hpeak (f.toNat+1) ?_ ?_ k).trans hNr
                  · intro m hm
                    rw [← hrt, ← Real.rpow_natCast]
                    apply Real.rpow_le_rpow_of_exponent_le hq1.le
                    have : m ≤ f.toNat := Nat.lt_succ_iff.mp hm
                    have : (m:ℝ) ≤ f := by rw [← hfn]; exact_mod_cast this
                    push_cast; linarith only [this, hf1]
                  · rw [← hrt, ← Real.rpow_natCast]
                    apply Real.rpow_le_rpow_of_exponent_le hq1.le
                    push_cast; rw [hfn]; linarith only [hf2]
            · intro ha₁ ha₂ hb₁ hb₂ hb12
              obtain ⟨hb1a, hb2a, hk⟩ := hf
              have hb1sq : b₁ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one b₁).mpr hb1a
              have hb2sq : b₂ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one b₂).mpr hb2a
              rw [abs_of_neg hb₁] at hb12
              have hnb1 : 0 < -b₁ := neg_pos.mpr hb₁
              have hb12sq : b₁ ^ 2 < b₂ ^ 2 := by
                rw [← neg_sq b₁]; exact pow_lt_pow_left₀ hb12 hnb1.le two_ne_zero
              have hzdef : zTwo a₁ b₁ a₂ b₂ = a₂ * (b₂ ^ 2 - 1) / (a₁ * (b₁ ^ 2 - 1)) := rfl
              generalize hq : -b₁ / b₂ = q
              generalize hz : zTwo a₁ b₁ a₂ b₂ = z at hzdef
              have hD : 0 < a₁ * (b₁ ^ 2 - 1) := mul_pos_of_neg_of_neg ha₁ (sub_neg.mpr hb1sq)
              have hN : 0 < a₂ * (b₂ ^ 2 - 1) := mul_pos_of_neg_of_neg ha₂ (sub_neg.mpr hb2sq)
              have hzpos : 0 < z := by rw [hzdef]; exact div_pos hN hD
              have hq0 : 0 < q := by rw [← hq]; exact div_pos hnb1 hb₂
              have hq1 : q < 1 := by rw [← hq, div_lt_one hb₂]; exact hb12
              have hqk : ∀ k : ℕ, q ^ k = (-b₁) ^ k / b₂ ^ k := fun k => by rw [← hq, div_pow]
              have hcmp : ∀ k : ℕ, q ^ k < z →
                  (-b₁) ^ k * (a₁ * (b₁ ^ 2 - 1)) < a₂ * (b₂ ^ 2 - 1) * b₂ ^ k := by
                intro k hle; rw [hqk, hzdef, div_lt_div_iff₀ (pow_pos hb₂ k) hD] at hle; exact hle
              have hcmp' : ∀ k : ℕ, z ≤ q ^ k →
                  a₂ * (b₂ ^ 2 - 1) * b₂ ^ k ≤ (-b₁) ^ k * (a₁ * (b₁ ^ 2 - 1)) := by
                intro k hle; rw [hqk, hzdef, div_le_div_iff₀ hD (pow_pos hb₂ k)] at hle; exact hle
              have hodd : ∀ k : ℕ, Odd k → h k = -a₁ * (-b₁) ^ k + a₂ * b₂ ^ k + c := by
                intro k hk'; rw [hk, hk'.neg_pow]; ring
              have hodd2 : ∀ k : ℕ, Odd k →
                  h (k+2) = -a₁ * (-b₁) ^ k * b₁ ^ 2 + a₂ * b₂ ^ k * b₂ ^ 2 + c := by
                intro k hk'; rw [hk, pow_add, pow_add, hk'.neg_pow]; ring
              have hdown : ∀ k : ℕ, Odd k → z ≤ q ^ k → h (k+2) ≤ h k := by
                intro k hk' hle; rw [hodd k hk', hodd2 k hk']; have := hcmp' k hle; linarith only [this]
              have heven : ∀ k : ℕ, Even k → h k < c := by
                intro k hk'; rw [hk]
                have h1 := mul_neg_of_neg_of_pos ha₁ (hk'.pow_pos hb₁.ne)
                have h2 := mul_neg_of_neg_of_pos ha₂ (pow_pos hb₂ k)
                linarith only [h1, h2]
              have hb2l : b₂ < 1 := (abs_lt.mp hb2a).2
              have hevs : ∀ k : ℕ, Even k → h k < h (k+1) := by
                intro k hk'; rw [hk, hk, pow_succ, pow_succ]
                have h3 : 0 < (a₁ * b₁ ^ k) * (b₁ - 1) :=
                  mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha₁ (hk'.pow_pos hb₁.ne)) (sub_neg.mpr (hb₁.trans one_pos))
                have h4 : 0 < (a₂ * b₂ ^ k) * (b₂ - 1) :=
                  mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha₂ (pow_pos hb₂ k)) (sub_neg.mpr hb2l)
                linarith only [h3, h4]
              have hoddlt : ∀ k : ℕ, Odd k → q ^ k < z → h k < c := by
                intro k hk' hle; rw [hodd k hk']; have h0 := hcmp k hle
                have hu : (-b₁) ^ k * (a₁ * (b₁ ^ 2 - 1)) = (-a₁ * (-b₁) ^ k) * (1 - b₁ ^ 2) := by ring
                have hv : a₂ * (b₂ ^ 2 - 1) * b₂ ^ k = (-a₂ * b₂ ^ k) * (1 - b₂ ^ 2) := by ring
                rw [hu, hv] at h0
                have hvpos : 0 < -a₂ * b₂ ^ k := mul_pos (neg_pos.mpr ha₂) (pow_pos hb₂ _)
                have hP := mul_lt_mul_of_pos_left (sub_lt_sub_left hb12sq 1) hvpos
                have hlt := lt_of_mul_lt_mul_right (h0.trans hP) (sub_nonneg.mpr hb1sq.le)
                linarith only [hlt]
              have hdec : ∀ m : ℕ, z ≤ q ^ (2*m+1) → h (2*m+1) ≤ h 1 := by
                intro m
                induction m with
                | zero => intro _; exact le_refl _
                | succ m ih =>
                  intro hle
                  have h' : z ≤ q ^ (2*m+1) := le_trans hle (pow_le_pow_of_le_one hq0.le hq1.le (by omega))
                  exact (hdown _ ⟨m, rfl⟩ h').trans (ih h')
              refine ⟨fun ⟨h1r, hrc⟩ => ?_, fun H => ?_⟩
              · have htend : Filter.Tendsto h Filter.atTop (nhds c) := by
                  have e : h = fun k => a₁ * b₁ ^ k + a₂ * b₂ ^ k + c := funext hk
                  rw [e]
                  have := (((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb1a).const_mul a₁).add
                    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb2a).const_mul a₂)).add_const c
                  simpa using this
                have hex : ∃ k, r < h k := (htend.eventually_const_lt hrc).exists
                classical
                refine ⟨Nat.find hex, hL _ (Nat.find_spec hex) (fun j hj => le_of_not_gt (Nat.find_min hex hj)), ?_, ?_⟩
                · refine ⟨?_, Nat.find_spec hex⟩
                  have hmin : ∀ j < Nat.find hex, h j ≤ r := fun j hj => le_of_not_gt (Nat.find_min hex hj)
                  have hspec := Nat.find_spec hex
                  have h01 : h 0 < h 1 := hevs 0 (by decide)
                  have hrt : q ^ (Real.logb q z) = z := Real.rpow_logb hq0 hq1.ne hzpos
                  have key : ∀ j : ℕ, (j : ℝ) ≤ Real.logb q z → z ≤ q ^ j := by
                    intro j hj
                    rw [← Real.rpow_natCast]
                    calc z = q ^ (Real.logb q z) := hrt.symm
                      _ ≤ q ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hj
                  generalize Nat.find hex = n at hmin hspec ⊢
                  have hn2 : 2 ≤ n := by
                    by_contra hc
                    interval_cases n
                    · exact absurd hspec (not_lt.mpr (h01.le.trans h1r))
                    · exact absurd hspec (not_lt.mpr h1r)
                  have ht : Real.logb q z ≤ (n : ℝ) := by
                    by_contra hc
                    rw [not_le] at hc
                    rcases Nat.even_or_odd n with he | ho
                    · have hn0 : 0 < n := lt_of_lt_of_le two_pos hn2
                      have hodd1 : Odd (n - 1) := Nat.Even.sub_odd (Nat.one_le_of_lt hn2) he odd_one
                      have e : n - 1 + 2 = n + 1 := by omega
                      have h1 := hdown (n-1) hodd1 (key _ (le_trans (Nat.cast_le.mpr (Nat.sub_le n 1)) hc.le))
                      rw [e] at h1
                      exact absurd hspec (not_lt.mpr (((hevs n he).le.trans h1).trans (hmin (n-1) (Nat.sub_lt hn0 one_pos))))
                    · have hn0 : 0 < n := lt_of_lt_of_le two_pos hn2
                      have hodd1 : Odd (n - 2) := Nat.Odd.sub_even hn2 ho even_two
                      have e : n - 2 + 2 = n := by omega
                      have h1 := hdown (n-2) hodd1 (key _ (le_trans (Nat.cast_le.mpr (Nat.sub_le n 2)) hc.le))
                      rw [e] at h1
                      exact absurd hspec (not_lt.mpr (h1.trans (hmin (n-2) (Nat.sub_lt hn0 two_pos))))
                  have := Int.ceil_le.mpr ht
                  omega
                · intro m hm; exact Nat.find_min' hex hm.2
              · apply hT
                have h1r : h 1 ≤ r := le_trans (le_max_left _ _) H
                have hcr : c ≤ r := le_trans (le_max_right _ _) H
                intro k
                rcases Nat.even_or_odd k with he | ho
                · exact (heven k he).le.trans hcr
                · obtain ⟨m, rfl⟩ := ho
                  by_cases hlt : q ^ (2*m+1) < z
                  · exact (hoddlt _ ⟨m, rfl⟩ hlt).le.trans hcr
                  · exact (hdec m (le_of_not_gt hlt)).trans h1r
            · intro ha1 ha2 hb1 hb2 hab
              have hb1e : b₁ = -b₂ := by rw [abs_of_neg hb1] at hab; linarith
              have hform : ∀ k, h k = (a₁ * (-1) ^ k + a₂) * b₂ ^ k + c := by
                intro k; rw [hf.2.2 k, hb1e, neg_pow]; ring
              have hb2le : b₂ < 1 := by rw [← hab]; exact hf.1
              have e0 := hform 0
              have e1 := hform 1
              rw [pow_zero, pow_zero, mul_one, mul_one] at e0
              rw [pow_one, pow_one] at e1
              refine ⟨fun ⟨h1r, hrc⟩ => ?_, fun hcr => hT (fun k => ?_)⟩
              · have htend : Filter.Tendsto h Filter.atTop (nhds c) := by
                  have e : h = fun k => a₁ * b₁ ^ k + a₂ * b₂ ^ k + c := funext hf.2.2
                  rw [e]
                  have t1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hf.1).const_mul a₁
                  have t2 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hf.2.1).const_mul a₂
                  have t3 := (t1.add t2).add_const c
                  rw [mul_zero, mul_zero, add_zero, zero_add] at t3
                  exact t3
                have ex : ∃ k, r < h k := (htend.eventually (lt_mem_nhds hrc)).exists
                classical
                have h0r : h 0 ≤ r := by
                  have q1 : 0 < -a₁ * (1 + b₂) := mul_pos (by linarith) (by linarith)
                  have q2 : 0 < -a₂ * (1 - b₂) := mul_pos (by linarith) (by linarith)
                  linarith
                have hn : 1 < Nat.find ex := by
                  by_contra hn1
                  have := Nat.find_spec ex
                  interval_cases hx : Nat.find ex
                  · exact absurd this (not_lt.mpr h0r)
                  · exact absurd this (not_lt.mpr h1r)
                exact ⟨Nat.find ex, hL _ (Nat.find_spec ex) (fun j hj => le_of_not_gt (Nat.find_min ex hj)),
                  ⟨hn, Nat.find_spec ex⟩, fun m hm => Nat.find_min' ex hm.2⟩
              · have h1r := le_trans (le_max_left _ _) hcr
                have hcr' := le_trans (le_max_right _ _) hcr
                rw [hform k]
                have p0 := pow_pos hb2 k
                rcases neg_one_pow_eq_or ℝ k with hpk | hpk <;> rw [hpk]
                · have := mul_neg_of_neg_of_pos (show a₁ * 1 + a₂ < 0 by linarith) p0
                  linarith
                · have hk0 : k ≠ 0 := by rintro rfl; norm_num at hpk
                  have p1 : b₂ ^ k ≤ b₂ := pow_le_of_le_one hb2.le hb2le.le hk0
                  rcases le_or_gt 0 (a₁ * -1 + a₂) with hs | hs
                  · have := mul_le_mul_of_nonneg_left p1 hs
                    linarith
                  · have := mul_neg_of_neg_of_pos hs p0
                    linarith
            · intro ha2 hb1 hb2 ha1 habs
              obtain ⟨hb1', hb2', hk⟩ := hf
              have hs1 : b₁ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one b₁).mpr hb1'
              have hab1 : |b₁| = -b₁ := abs_of_neg hb1
              have hab2 : |b₂| = -b₂ := abs_of_neg hb2
              rw [hab1, hab2] at habs
              have hb1n : 0 < -b₁ := neg_pos.mpr hb1
              have hb2n : 0 < -b₂ := neg_pos.mpr hb2
              have ha2n : 0 < -a₂ := neg_pos.mpr ha2
              have hp0 : 0 < b₂ ^ 2 := by rw [← neg_sq]; exact pow_pos hb2n 2
              have hps : b₂ ^ 2 < b₁ ^ 2 := by
                rw [← neg_sq b₂, ← neg_sq b₁]; exact pow_lt_pow_left₀ habs hb2n.le two_ne_zero
              set s := b₁ ^ 2 with hsdef
              set p := b₂ ^ 2 with hpdef
              have hs0 : 0 < s := lt_trans hp0 hps
              clear_value s p
              have h1s : 0 < 1 - s := sub_pos.mpr hs1
              have h1p : 0 < 1 - p := sub_pos.mpr (hps.trans hs1)
              have hsp : 0 < s - p := sub_pos.mpr hps
              have heven : ∀ m : ℕ, h (2 * m) = a₁ * s ^ m + a₂ * p ^ m + c := by
                intro m; rw [hsdef, hpdef, hk, pow_mul, pow_mul]
              have hodd : ∀ m : ℕ, h (2 * m + 1) = a₁ * b₁ * s ^ m + a₂ * b₂ * p ^ m + c := by
                intro m; rw [hsdef, hpdef, hk, pow_succ, pow_succ, pow_mul, pow_mul]; ring
              set z := zOne a₁ b₁ a₂ b₂ with hzdef
              have hz : z = (-a₂) * (1 - p) / (a₁ * (1 - s)) := by
                rw [hzdef, hsdef, hpdef]; simp only [zOne]; ring
              have hden : 0 < a₁ * (1 - s) := mul_pos ha1 h1s
              have hz0 : 0 < z := by
                rw [hz]; exact div_pos (mul_pos ha2n h1p) hden
              have hzmul : a₁ * (1 - s) * z = -a₂ * (1 - p) := by
                rw [hz]; exact mul_div_cancel₀ _ hden.ne'
              clear_value z
              have hstep : ∀ j : ℕ, h (2 * (j + 1)) - h (2 * j) = a₁ * (1 - s) * (z * p ^ j - s ^ j) := by
                intro j; rw [heven, heven, pow_succ, pow_succ]; linear_combination (-(p ^ j)) * hzmul
              have hostep : ∀ j : ℕ, h (2 * (j + 1) + 1) - h (2 * j + 1) =
                  a₁ * b₁ * s ^ j * (s - 1) + a₂ * b₂ * p ^ j * (p - 1) := by
                intro j; rw [hodd, hodd, pow_succ, pow_succ]; ring
              have hodd_bd : ∀ m : ℕ, h (2 * m + 1) ≤ max (h 1) c := by
                intro m
                induction m with
                | zero => exact le_max_left _ _
                | succ m ih =>
                  by_cases hpos : h (2 * (m + 1) + 1) ≤ c
                  · exact le_trans hpos (le_max_right _ _)
                  · push_neg at hpos
                    refine le_trans ?_ ih
                    have e1 := hodd (m + 1)
                    rw [e1, pow_succ, pow_succ] at hpos
                    have hst := hostep m
                    have hpm : 0 < p ^ m := pow_pos hp0 m
                    have hY : 0 < (-a₂) * (-b₂) * p ^ m := mul_pos (mul_pos ha2n hb2n) hpm
                    have hlt : a₁ * (-b₁) * s ^ m * s < (-a₂) * (-b₂) * p ^ m * p := by
                      linarith only [hpos]
                    have f1 : 0 ≤ ((-a₂) * (-b₂) * p ^ m * p - a₁ * (-b₁) * s ^ m * s) * (1 - s) :=
                      mul_nonneg (sub_nonneg.mpr hlt.le) h1s.le
                    have f2 : 0 ≤ ((-a₂) * (-b₂) * p ^ m) * (s - p) := mul_nonneg hY.le hsp.le
                    have hkey : s * (a₁ * (-b₁) * s ^ m * (1 - s)) ≤ s * ((-a₂) * (-b₂) * p ^ m * (1 - p)) := by
                      linarith only [f1, f2]
                    have hkey2 := le_of_mul_le_mul_left hkey hs0
                    linarith only [hkey2, hst]
              have uni : ∀ (f : ℕ → ℝ) (M : ℕ), (∀ j < M, f j ≤ f (j + 1)) →
                  (∀ j, M ≤ j → f (j + 1) ≤ f j) → ∀ m, f m ≤ f M := by
                intro f M h1 h2 m
                rcases le_total m M with hm | hm
                · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
                  clear hm h2
                  induction d with
                  | zero => exact le_rfl
                  | succ d ih =>
                    exact le_trans (ih (fun j hj => h1 j (Nat.lt_of_lt_of_le hj (Nat.le_succ _))))
                      (h1 (m + d) (Nat.lt_succ_self _))
                · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
                  clear hm h1
                  induction d with
                  | zero => exact le_rfl
                  | succ d ih => exact le_trans (h2 (M + d) (Nat.le_add_right M d)) ih
              have core : ∀ M : ℕ, (∀ j < M, s ^ j ≤ z * p ^ j) → (∀ j, M ≤ j → z * p ^ j ≤ s ^ j) →
                  h (2 * M) ≤ r → h 1 ≤ r → ∀ k, h k ≤ r := by
                intro M hA hB hM h1r k
                have hcM : c ≤ h (2 * M) := by
                  rw [heven]
                  have hb := hB M le_rfl
                  have hpm : 0 < p ^ M := pow_pos hp0 M
                  have h4 : a₁ * (1 - s) * (z * p ^ M) ≤ a₁ * (1 - s) * s ^ M :=
                    mul_le_mul_of_nonneg_left hb hden.le
                  rw [← mul_assoc, hzmul] at h4
                  have e : 0 ≤ ((-a₂) * p ^ M) * (s - p) := mul_nonneg (mul_pos ha2n hpm).le hsp.le
                  have h3 : (1 - s) * 0 ≤ (1 - s) * (a₁ * s ^ M + a₂ * p ^ M) := by
                    linarith only [h4, e]
                  exact le_add_of_nonneg_left (le_of_mul_le_mul_left h3 h1s)
                obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
                · have := uni (fun j => h (2 * j)) M
                    (fun j hj => by
                      show h (2 * j) ≤ h (2 * (j + 1))
                      rw [← sub_nonneg, hstep j]
                      exact mul_nonneg hden.le (sub_nonneg.mpr (hA j hj)))
                    (fun j hj => by
                      show h (2 * (j + 1)) ≤ h (2 * j)
                      rw [← sub_nonpos, hstep j]
                      exact mul_nonpos_of_nonneg_of_nonpos hden.le (sub_nonpos.mpr (hB j hj))) m
                  exact le_trans this hM
                · exact (hodd_bd m).trans (max_le h1r (hcM.trans hM))
              refine ⟨?_, ?_⟩
              · rintro ⟨-, h0, hE⟩
                classical
                have hex : ∃ k, r < h k := ⟨_, hE⟩
                have hne : Nat.find hex ≠ 0 := by
                  intro h0'; have := Nat.find_spec hex; rw [h0'] at this; exact absurd this (not_lt.mpr h0)
                refine ⟨Nat.find hex, hL _ (Nat.find_spec hex)
                  (fun j hj => le_of_not_gt (Nat.find_min hex hj)), ⟨?_, ?_, Nat.find_spec hex⟩, ?_⟩
                · exact Nat.one_le_iff_ne_zero.mpr hne
                · have h1 := Nat.find_min' hex hE
                  omega
                · rintro m ⟨-, -, hm⟩; exact Nat.find_min' hex hm
              · rintro (⟨hz1, hmax⟩ | ⟨hz1, h0⟩)
                · apply hT
                  have h1r : h 1 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
                  have hEr := le_trans (le_max_right _ _) hmax
                  have hq : 1 < b₁ / b₂ := by rw [lt_div_iff_of_neg hb2]; linarith only [habs]
                  set t := Real.logb (b₁ / b₂) z with htdef
                  have ht0 : 0 < t := by
                    rw [htdef]; exact Real.logb_pos hq hz1
                  clear_value t
                  have hqpow : ∀ j : ℕ, (b₁ / b₂) ^ (2 * j) = s ^ j / p ^ j := by
                    intro j; rw [div_pow, pow_mul, pow_mul, hsdef, hpdef]
                  have hfl : 0 ≤ ⌊t / 2⌋ := Int.floor_nonneg.mpr (div_nonneg ht0.le zero_le_two)
                  refine core (⌊t / 2⌋.toNat + 1) ?_ ?_ ?_ h1r
                  · intro j hj
                    have hj' : (j : ℤ) ≤ ⌊t / 2⌋ := by omega
                    have hjr : ((j : ℤ) : ℝ) ≤ t / 2 := Int.le_floor.mp hj'
                    rw [Int.cast_natCast, le_div_iff₀ two_pos] at hjr
                    have : ((2 * j : ℕ) : ℝ) ≤ t := by rw [Nat.cast_mul, Nat.cast_two, mul_comm]; exact hjr
                    rw [htdef, Real.le_logb_iff_rpow_le hq hz0, Real.rpow_natCast, hqpow,
                      div_le_iff₀ (pow_pos hp0 j)] at this
                    exact this
                  · intro j hj
                    have hj' : ⌊t / 2⌋ < (j : ℤ) := by omega
                    have hjr : t / 2 < ((j : ℤ) : ℝ) := Int.floor_lt.mp hj'
                    rw [Int.cast_natCast, div_lt_iff₀ two_pos] at hjr
                    have : t < ((2 * j : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_two, mul_comm]; exact hjr
                    rw [htdef, Real.logb_lt_iff_lt_rpow hq hz0, Real.rpow_natCast, hqpow,
                      lt_div_iff₀ (pow_pos hp0 j)] at this
                    exact this.le
                  · have : (evenFloor t + 2).toNat = 2 * (⌊t / 2⌋.toNat + 1) := by
                      simp only [evenFloor]; generalize ⌊t / 2⌋ = n at hfl ⊢; omega
                    rw [this] at hEr; exact hEr
                · apply hT
                  have hzle : -a₂ * (1 - p) ≤ a₁ * (1 - s) := by
                    have := mul_le_mul_of_nonneg_left hz1 hden.le
                    rw [hzmul, mul_one] at this; exact this
                  have h1r : h 1 ≤ r := by
                    have e0 := heven 0
                    simp only [Nat.mul_zero, pow_zero, mul_one] at e0
                    have e1 := hodd 0
                    simp only [Nat.mul_zero, Nat.zero_add, pow_zero, mul_one] at e1
                    have f : 0 < (-a₂) * (s - p) := mul_pos ha2n hsp
                    have g1 : 0 ≤ (-a₂) * (b₂ - b₁) := mul_nonneg ha2n.le (by linarith only [habs])
                    have g3 : 0 < (1 - s) * (a₁ + a₂) := by linarith only [hzle, f]
                    have hsum : 0 < a₁ + a₂ := pos_of_mul_pos_right g3 h1s.le
                    have g2 : 0 < (a₁ + a₂) * (-b₁) := mul_pos hsum hb1n
                    linarith only [e0, e1, g1, g2, hsum, h0]
                  refine core 0 (fun j hj => absurd hj (Nat.not_lt_zero _)) ?_ (by rw [Nat.mul_zero]; exact h0) h1r
                  intro j _
                  exact ((mul_le_mul_of_nonneg_right hz1 (pow_pos hp0 j).le).trans_eq (one_mul _)).trans
                    (pow_le_pow_left₀ hp0.le hps.le j)
            · intro ha2 hb1 hb2 ha1 habs
              obtain ⟨hb1', hb2', hk⟩ := hf
              rw [abs_of_neg hb1] at hb1' habs
              rw [abs_of_neg hb2] at hb2' habs
              have hu : 0 < -b₁ := neg_pos.mpr hb1
              have hv : 0 < -b₂ := neg_pos.mpr hb2
              have h0e : h 0 = a₁ + a₂ + c := by rw [hk, pow_zero, pow_zero, mul_one, mul_one]
              have h1e : h 1 = a₁ * b₁ + a₂ * b₂ + c := by rw [hk, pow_one, pow_one]
              obtain ⟨s, hsdef⟩ : ∃ s, b₁ ^ 2 = s := ⟨_, rfl⟩
              obtain ⟨p, hpdef⟩ : ∃ p, b₂ ^ 2 = p := ⟨_, rfl⟩
              have hs1 : s < 1 := by rw [← hsdef, ← neg_sq]; exact pow_lt_one₀ hu.le hb1' two_ne_zero
              have hp1 : p < 1 := by rw [← hpdef, ← neg_sq]; exact pow_lt_one₀ hv.le hb2' two_ne_zero
              have hp0 : 0 < p := by rw [← hpdef, ← neg_sq]; exact pow_pos hv 2
              have hsp : s < p := by
                rw [← hsdef, ← hpdef, ← neg_sq b₁, ← neg_sq b₂]; exact pow_lt_pow_left₀ habs hu.le two_ne_zero
              have hs0 : 0 < s := by rw [← hsdef, ← neg_sq]; exact pow_pos hu 2
              have hodd : ∀ m : ℕ, h (2 * m + 1) = a₁ * b₁ * s ^ m + a₂ * b₂ * p ^ m + c := by
                intro m; rw [hk, pow_succ, pow_succ, pow_mul, pow_mul, hsdef, hpdef]; ring
              obtain ⟨z, hzdef⟩ : ∃ z, zOne a₁ b₁ a₂ b₂ = z := ⟨_, rfl⟩
              rw [hzdef]
              have hden : 0 < a₁ * (1 - s) := mul_pos ha1 (sub_pos.mpr hs1)
              have hzmul : a₁ * (1 - s) * z = -a₂ * (1 - p) := by
                rw [← hzdef, zOne, hsdef, hpdef, mul_neg, mul_div_cancel₀ _ hden.ne', neg_mul]
              have hz0 : 0 < z := by
                have := hzmul; rw [mul_comm] at this
                exact pos_of_mul_pos_left (this ▸ mul_pos (neg_pos.mpr ha2) (sub_pos.mpr hp1)) hden.le
              have hostep : ∀ j : ℕ, h (2 * (j + 1) + 1) - h (2 * j + 1) =
                  a₁ * (1 - s) * ((-b₁) * s ^ j - z * ((-b₂) * p ^ j)) := by
                intro j; rw [hodd, hodd, pow_succ, pow_succ]; linear_combination ((-b₂) * p ^ j) * hzmul
              have heven_bd : h 0 ≤ r → c ≤ r → ∀ m, h (2 * m) ≤ r := by
                intro h0r hcr m
                have hpw : a₂ * p ^ m ≤ a₂ * s ^ m :=
                  mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hs0.le hsp.le m) ha2.le
                rw [hk, pow_mul, pow_mul, hsdef, hpdef]
                rcases le_total 0 (a₁ + a₂) with h3 | h3
                · have := mul_le_of_le_one_right h3 (pow_le_one₀ (n := m) hs0.le hs1.le)
                  linarith only [this, hpw, h0r, h0e]
                · have := mul_nonpos_of_nonpos_of_nonneg h3 (pow_pos hs0 m).le
                  linarith only [this, hpw, hcr]
              have uni : ∀ (f : ℕ → ℝ) (M : ℕ), (∀ j < M, f j ≤ f (j + 1)) →
                  (∀ j, M ≤ j → f (j + 1) ≤ f j) → ∀ m, f m ≤ f M := by
                intro f M h1 h2 m
                rcases le_total m M with hm | hm
                · have key : ∀ d, m + d ≤ M → f m ≤ f (m + d) := by
                    intro d
                    induction d with
                    | zero => intro _; simp
                    | succ d ih => intro hd; exact le_trans (ih (by omega)) (h1 _ (by omega))
                  have := key (M - m) (by omega)
                  rwa [Nat.add_sub_cancel' hm] at this
                · have key : ∀ d, f (M + d) ≤ f M := by
                    intro d
                    induction d with
                    | zero => simp
                    | succ d ih => exact le_trans (h2 (M + d) (Nat.le_add_right M d)) ih
                  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
                  exact key d
              have haz : a₁ * z ≤ -a₂ := by
                have hq : 0 ≤ (-a₂) * (p - s) := mul_nonneg (neg_pos.mpr ha2).le (sub_nonneg.mpr hsp.le)
                exact le_of_mul_le_mul_left (by linarith only [hzmul, hq] : (1 - s) * (a₁ * z) ≤ (1 - s) * (-a₂))
                  (sub_pos.mpr hs1)
              have core : ∀ M : ℕ, (∀ j < M, z * ((-b₂) * p ^ j) ≤ (-b₁) * s ^ j) →
                  (∀ j, M ≤ j → (-b₁) * s ^ j ≤ z * ((-b₂) * p ^ j)) →
                  h (2 * M + 1) ≤ r → h 0 ≤ r → ∀ k, h k ≤ r := by
                intro M hA hB hM h0r k
                have hcM : c ≤ h (2 * M + 1) := by
                  have e1 := mul_le_mul_of_nonneg_left (hB M le_rfl) ha1.le
                  have e2 := mul_le_mul_of_nonneg_right haz (mul_pos hv (pow_pos hp0 M)).le
                  rw [hodd]; linarith only [e1, e2]
                obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
                · exact heven_bd h0r (hcM.trans hM) m
                · have := uni (fun j => h (2 * j + 1)) M
                    (fun j _ => by
                      have e := hostep j
                      have hn : 0 ≤ a₁ * (1 - s) * ((-b₁) * s ^ j - z * ((-b₂) * p ^ j)) :=
                        mul_nonneg hden.le (sub_nonneg.mpr (hA j ‹_›))
                      show h (2 * j + 1) ≤ h (2 * (j + 1) + 1); linarith only [e, hn])
                    (fun j hj => by
                      have e := hostep j
                      have hn : a₁ * (1 - s) * ((-b₁) * s ^ j - z * ((-b₂) * p ^ j)) ≤ 0 :=
                        mul_nonpos_of_nonneg_of_nonpos hden.le (sub_nonpos.mpr (hB j hj))
                      show h (2 * (j + 1) + 1) ≤ h (2 * j + 1); linarith only [e, hn]) m
                  exact le_trans this hM
              refine ⟨?_, ?_⟩
              · rintro ⟨-, h0, hE⟩
                classical
                have hex : ∃ k, r < h k := ⟨_, hE⟩
                have hs := Nat.find_spec hex
                have hmin : ∀ j < Nat.find hex, h j ≤ r := fun j hj => le_of_not_gt (Nat.find_min hex hj)
                have hne : Nat.find hex ≠ 0 := by
                  intro h0'; rw [h0'] at hs; exact absurd h0 (not_le.mpr hs)
                have hle := Nat.find_min' hex hE
                exact ⟨Nat.find hex, hL _ hs hmin, ⟨Nat.one_le_iff_ne_zero.mpr hne, by omega, hs⟩,
                  fun m hm => Nat.find_min' hex hm.2.2⟩
              · have hq0 : 0 < b₁ / b₂ := div_pos_of_neg_of_neg hb1 hb2
                have hq1 : b₁ / b₂ < 1 := by rw [div_lt_iff_of_neg hb2]; linarith only [habs]
                rintro (⟨hz1, hmax⟩ | ⟨hz1, hmax⟩)
                · apply hT
                  have h0r : h 0 ≤ r := le_trans (le_max_left _ _) hmax
                  have h1r : h 1 ≤ r := le_trans (le_max_right _ _) hmax
                  have hpows : ∀ j : ℕ, s ^ j ≤ p ^ j := fun j => pow_le_pow_left₀ hs0.le hsp.le j
                  have hb12 : -b₁ ≤ z * (-b₂) := by
                    rw [div_le_iff_of_neg hb2] at hz1; linarith only [hz1]
                  refine core 0 (fun j hj => absurd hj (Nat.not_lt_zero _)) ?_ (by rw [Nat.mul_zero, Nat.zero_add]; exact h1r) h0r
                  intro j _
                  have h1 := hpows j
                  have h2 : 0 ≤ z * (-b₂) := mul_nonneg hz0.le (neg_pos.mpr hb2).le
                  exact (mul_le_mul hb12 h1 (pow_pos hs0 j).le h2).trans_eq (mul_assoc _ _ _)
                · apply hT
                  have h0r : h 0 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
                  have hEr := le_trans (le_max_right _ _) hmax
                  obtain ⟨t, htdef⟩ : ∃ t, Real.logb (b₁ / b₂) z = t := ⟨_, rfl⟩
                  rw [htdef] at hEr
                  have ht1 : 1 < t := by
                    rw [← htdef, Real.lt_logb_iff_rpow_lt_of_base_lt_one hq0 hq1 hz0, Real.rpow_one]; exact hz1
                  have hfl : 0 ≤ ⌊(t - 1) / 2⌋ := Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr ht1.le) zero_le_two)
                  have key : ∀ j : ℕ, (j : ℤ) ≤ ⌊(t - 1) / 2⌋ ↔ z * ((-b₂) * p ^ j) ≤ (-b₁) * s ^ j := by
                    intro j
                    have e : ((j : ℤ) : ℝ) ≤ (t - 1) / 2 ↔ ((2 * j + 1 : ℕ) : ℝ) ≤ t := by
                      push_cast; constructor <;> intro hh <;> linarith only [hh]
                    rw [Int.le_floor, e, ← htdef, Real.le_logb_iff_rpow_le_of_base_lt_one hq0 hq1 hz0,
                      Real.rpow_natCast, ← neg_div_neg_eq, div_pow, pow_succ, pow_succ, pow_mul, pow_mul, neg_sq,
                      neg_sq, hsdef, hpdef, le_div_iff₀ (mul_pos (pow_pos hp0 j) (neg_pos.mpr hb2)), mul_comm _ (-b₂),
                      mul_comm _ (-b₁)]
                  refine core (⌊(t - 1) / 2⌋.toNat + 1) (fun j hj => (key j).mp (by omega))
                    (fun j hj => (lt_of_not_ge (fun hc => absurd ((key j).mpr hc) (by omega))).le) ?_ h0r
                  have : (oddFloor t + 2).toNat = 2 * (⌊(t - 1) / 2⌋.toNat + 1) + 1 := by
                    simp only [oddFloor]; omega
                  exact this ▸ hEr
            · intro ha2 hb1 hb2 ha1 h1r
              obtain ⟨hb1a, hb2a, hk⟩ := hf
              have hgen : ∀ x y : ℝ, |y| < 1 → ∀ k : ℕ, k ≠ 0 → x * y ^ k ≤ |x| * |y| := by
                intro x y hy k hk0
                calc x * y ^ k ≤ |x * y ^ k| := le_abs_self _
                  _ = |x| * |y| ^ k := by rw [abs_mul, abs_pow]
                  _ ≤ |x| * |y| := mul_le_mul_of_nonneg_left (pow_le_of_le_one (abs_nonneg _) hy.le hk0) (abs_nonneg _)
              apply hT
              intro k
              have e0 := hk 0
              have e1 := hk 1
              simp at e0 e1
              rcases Nat.eq_zero_or_pos k with rfl | hkp
              · rw [e0]; nlinarith
              rw [hk k]
              have q1 := hgen a₁ b₁ hb1a k hkp.ne'
              have q2 := hgen a₂ b₂ hb2a k hkp.ne'
              rw [abs_of_neg ha1, abs_of_neg hb1] at q1
              rw [abs_of_neg ha2, abs_of_neg hb2] at q2
              nlinarith
          have hJ : ∀ a b c d : ℝ, IsJordanForm h a b c d → JordanCases h r L a b c d := by
            clear hDiag
            intro a b c d hf
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro hb hc
              have key : ∀ S : Set ℕ, (∀ k ∈ S, r < h k) →
                  (∀ n, r < h n → (∀ j < n, h j ≤ r) → n ∈ S) → (∃ k, r < h k) → EqMin L S := by
                intro S h1 h2 hex
                classical
                have hn := Nat.find_spec hex
                have hmin : ∀ j < Nat.find hex, h j ≤ r := fun j hj => not_lt.mp (Nat.find_min hex hj)
                exact ⟨Nat.find hex, hL _ hn hmin, h2 _ hn hmin, fun k hk => Nat.find_min' hex (h1 k hk)⟩
              obtain ⟨hb1, hk⟩ := hf
              have hb1' : b < 1 := (abs_lt.mp hb1).2
              have hcb : c * (b - 1) < 0 := mul_neg_of_pos_of_neg hc (sub_neg.mpr hb1')
              have hc0 : c ≠ 0 := hc.ne'
              have hb0 : b - 1 ≠ 0 := (sub_neg.mpr hb1').ne
              set z := zThree a b c with hzdef
              have ez : c * (b - 1) * z = a * b - a * b ^ 2 - c * b := by
                rw [hzdef]; unfold zThree; rw [mul_comm]; exact div_mul_cancel₀ _ (mul_ne_zero hc0 hb0)
              have hstep : ∀ k : ℕ, b * (h (k+1) - h k) = b ^ k * (c * (b - 1) * ((k:ℝ) - z)) := by
                intro k
                have e1 : h (k+1) = a * b^(k+1) + c * ((k:ℝ)+1) * b^k + d := by
                  rw [hk, Nat.add_sub_cancel, Nat.cast_succ]
                have e0 : b * h k = a * b^(k+1) + c * (k:ℝ) * b^k + b * d := by
                  rcases k with _ | j
                  · rw [hk]; simp only [Nat.cast_zero, mul_zero, zero_mul, pow_zero, zero_add, pow_one, add_zero]; ring
                  · rw [hk, Nat.add_sub_cancel]; ring
                rw [mul_sub, e0, e1]
                linear_combination (b^k) * ez
              have hup : ∀ k : ℕ, (k:ℝ) < z → h k < h (k+1) := by
                intro k hkz
                have hpos : 0 < b * (h (k+1) - h k) := by
                  rw [hstep k]
                  exact mul_pos (pow_pos hb k) (mul_pos_of_neg_of_neg hcb (sub_neg.mpr hkz))
                exact sub_pos.mp (pos_of_mul_pos_right hpos hb.le)
              have hdown : ∀ k : ℕ, z ≤ (k:ℝ) → h (k+1) ≤ h k := by
                intro k hkz
                have hneg : b * (h (k+1) - h k) ≤ 0 := by
                  rw [hstep k]
                  exact mul_nonpos_of_nonneg_of_nonpos (pow_pos hb k).le
                    (mul_nonpos_of_nonpos_of_nonneg hcb.le (sub_nonneg.mpr hkz))
                exact sub_nonpos.mp (le_of_mul_le_mul_left (hneg.trans (mul_zero b).ge) hb)
              set m := ⌈z⌉.toNat with hm
              have inc : ∀ i j : ℕ, i ≤ j → j ≤ m → h i ≤ h j := by
                intro i j hij
                induction j, hij using Nat.le_induction with
                | base => intro _; exact le_refl _
                | succ j hij ih =>
                  intro hjm
                  have hjz : (j:ℝ) < z := by
                    have h1 : (j:ℤ) < ⌈z⌉ := Int.lt_toNat.mp (by omega)
                    have h2 := Int.lt_ceil.mp h1
                    rwa [Int.cast_natCast] at h2
                  exact le_trans (ih (by omega)) (hup j hjz).le
              have dec : ∀ i j : ℕ, i ≤ j → m ≤ i → h j ≤ h i := by
                intro i j hij
                induction j, hij using Nat.le_induction with
                | base => intro _; exact le_refl _
                | succ j hij ih =>
                  intro hmi
                  have hjz : z ≤ (j:ℝ) := by
                    have h1 : ⌈z⌉ ≤ (j:ℤ) := Int.toNat_le.mp (by omega)
                    have h2 := Int.ceil_le.mp h1
                    rwa [Int.cast_natCast] at h2
                  exact le_trans (hdown j hjz) (ih hmi)
              have hmax : ∀ k, h k ≤ h m := by
                intro k
                rcases le_total k m with hkm | hkm
                · exact inc k m hkm le_rfl
                · exact dec m k hkm le_rfl
              refine ⟨?_, ?_⟩
              · rintro ⟨hz, h0, hrm⟩
                apply key
                · intro k hk; exact hk.2.2
                · intro n hn hmin
                  refine ⟨Nat.zero_le _, ?_, hn⟩
                  have hnm : n ≤ m := by
                    by_contra hc'
                    push Not at hc'
                    exact absurd hrm (not_lt.mpr (hmin m hc'))
                  have hmz : (m:ℤ) = ⌈z⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg hz.le)
                  omega
                · exact ⟨m, hrm⟩
              · rintro (⟨hz, hm'⟩ | ⟨hz, h0⟩)
                · exact hT (fun k => le_trans (hmax k) hm')
                · have hm0 : m = 0 := by
                    rw [hm, Int.toNat_eq_zero]
                    exact Int.ceil_le.mpr (by rw [Int.cast_zero]; exact hz)
                  rw [hm0] at hmax
                  exact hT (fun k => le_trans (hmax k) h0)
            · intro hb hc
              have key : ∀ S : Set ℕ, (∀ k ∈ S, r < h k) →
                  (∀ n, r < h n → (∀ j < n, h j ≤ r) → n ∈ S) → (∃ k, r < h k) → EqMin L S := by
                intro S h1 h2 hex
                classical
                have hn := Nat.find_spec hex
                have hmin : ∀ j < Nat.find hex, h j ≤ r := fun j hj => not_lt.mp (Nat.find_min hex hj)
                exact ⟨Nat.find hex, hL _ hn hmin, h2 _ hn hmin, fun k hk => Nat.find_min' hex (h1 k hk)⟩
              obtain ⟨hb1, hk⟩ := hf
              have hb1' : b < 1 := (abs_lt.mp hb1).2
              have hcb : 0 < c * (b - 1) := mul_pos_of_neg_of_neg hc (sub_neg.mpr hb1')
              have hc0 : c ≠ 0 := hc.ne
              have hb0 : b - 1 ≠ 0 := (sub_neg.mpr hb1').ne
              set z := zThree a b c with hzdef
              have ez : c * (b - 1) * z = a * b - a * b ^ 2 - c * b := by
                rw [hzdef]; unfold zThree; rw [mul_comm]; exact div_mul_cancel₀ _ (mul_ne_zero hc0 hb0)
              have e1 : ∀ k : ℕ, h (k+1) = a * b^(k+1) + c * ((k:ℝ)+1) * b^k + d := by
                intro k; rw [hk, Nat.add_sub_cancel, Nat.cast_succ]
              have e0 : ∀ k : ℕ, b * h k = a * b^(k+1) + c * (k:ℝ) * b^k + b * d := by
                intro k
                rcases k with _ | j
                · rw [hk]; simp only [Nat.cast_zero, mul_zero, zero_mul, pow_zero, zero_add, pow_one, add_zero]; ring
                · rw [hk, Nat.add_sub_cancel]; ring
              have hstep : ∀ k : ℕ, b * (h (k+1) - h k) = b ^ k * (c * (b - 1) * ((k:ℝ) - z)) := by
                intro k
                rw [mul_sub, e0 k, e1 k]
                linear_combination (b^k) * ez
              have hstep' : ∀ k : ℕ, b * (h (k+1) - h k) =
                  b ^ k * ((b - 1) * (a * b + c * ((k:ℝ) + 1)) + c) := by
                intro k
                rw [mul_sub, e0 k, e1 k]
                ring
              have hdk : ∀ k : ℕ, b * (h (k+1) - d) = b ^ (k+1) * (a * b + c * ((k:ℝ) + 1)) := by
                intro k
                rw [e1]; ring
              have hdown : ∀ k : ℕ, (k:ℝ) ≤ z → h (k+1) ≤ h k := by
                intro k hkz
                have hneg : b * (h (k+1) - h k) ≤ 0 := by
                  rw [hstep k]
                  exact mul_nonpos_of_nonneg_of_nonpos (pow_pos hb k).le
                    (mul_nonpos_of_nonneg_of_nonpos hcb.le (sub_nonpos.mpr hkz))
                exact sub_nonpos.mp (le_of_mul_le_mul_left (hneg.trans (mul_zero b).ge) hb)
              have hbelow : ∀ k : ℕ, (k:ℤ) ≤ ⌈z⌉ → h k ≤ h 0 := by
                intro k
                induction k with
                | zero => intro _; exact le_refl _
                | succ k ih =>
                  intro hkz
                  have hkz' : (k:ℝ) < z := by
                    have h1 : (k:ℤ) < ⌈z⌉ := by omega
                    have h2 := Int.lt_ceil.mp h1
                    rwa [Int.cast_natCast] at h2
                  exact le_trans (hdown k hkz'.le) (ih (by omega))
              have hbound : ∀ k : ℕ, h k ≤ max (h 0) d := by
                intro k
                induction k with
                | zero => exact le_max_left _ _
                | succ k ih =>
                  by_cases hkd : h (k+1) ≤ d
                  · exact le_trans hkd (le_max_right _ _)
                  · push Not at hkd
                    have hp : 0 < a * b + c * ((k:ℝ) + 1) := by
                      have h1 : 0 < b * (h (k+1) - d) := mul_pos hb (by linarith)
                      rw [hdk k] at h1
                      exact (pos_iff_pos_of_mul_pos h1).mp (pow_pos hb _)
                    have h2 : b * (h (k+1) - h k) < 0 := by
                      rw [hstep' k]
                      exact mul_neg_of_pos_of_neg (pow_pos hb k)
                        (add_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hb1') hp) hc)
                    have h3 : h (k+1) < h k :=
                      sub_neg.mp (lt_of_mul_lt_mul_left (h2.trans_eq (mul_zero b).symm) hb.le)
                    linarith
              refine ⟨?_, ?_⟩
              · rintro ⟨h0, hrd⟩
                apply key
                · intro k hk; exact hk.2
                · intro n hn hmin
                  refine ⟨?_, hn⟩
                  refine max_le (le_of_not_gt fun hc' => absurd hn (not_lt.mpr ((hbelow n (by omega)).trans h0)))
                    (Int.natCast_nonneg n)
                · have hlim : Filter.Tendsto (fun k : ℕ => a * b * b ^ k + c * ((k:ℝ) * b ^ k) + c * b ^ k + d)
                      Filter.atTop (nhds (a * b * 0 + c * 0 + c * 0 + d)) := by
                    have t1 := tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb1'
                    have t2 := tendsto_self_mul_const_pow_of_lt_one hb.le hb1'
                    exact (((t1.const_mul (a*b)).add (t2.const_mul c)).add (t1.const_mul c)).add_const d
                  simp only [mul_zero, add_zero, zero_add] at hlim
                  obtain ⟨k, hk'⟩ := (hlim.eventually (lt_mem_nhds hrd)).exists
                  refine ⟨k+1, ?_⟩
                  have : h (k+1) = a * b * b ^ k + c * ((k:ℝ) * b ^ k) + c * b ^ k + d := by
                    rw [e1]; ring
                  rw [this]; exact hk'
              · intro hmax
                exact hT (fun k => le_trans (hbound k) hmax)
            · intro hb hc
              obtain ⟨hb1, hk⟩ := hf
              have hb2 : b ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one b).mpr hb1
              have hb2' : b ^ 2 - 1 < 0 := sub_neg.mpr hb2
              have hcz : c * (b ^ 2 - 1) * zFour a b c = a * b - a * b ^ 3 - 2 * c * b ^ 2 := by
                unfold zFour
                rw [mul_comm]; exact div_mul_cancel₀ _ (mul_ne_zero hc.ne hb2'.ne)
              have hstep : ∀ k : ℕ, b * (h (k + 2) - h k) =
                  b ^ k * (c * (b ^ 2 - 1) * ((k : ℝ) - zFour a b c)) := by
                intro k
                rw [mul_sub (c * (b ^ 2 - 1)), hcz, hk, hk]
                rcases k with _ | j
                · simp only [Nat.cast_zero, Nat.zero_add, Nat.add_one_sub_one, pow_zero, mul_zero, pow_one,
                    Nat.cast_ofNat, zero_mul, add_zero]; ring
                · simp only [Nat.add_sub_cancel, show j + 1 + 2 - 1 = j + 2 by omega, Nat.cast_add,
                    Nat.cast_one, Nat.cast_ofNat]
                  ring
              have hlim : Filter.Tendsto h Filter.atTop (nhds d) := by
                have e : h = fun k : ℕ => a * b ^ k + (c / b) * ((k : ℝ) * b ^ k) + d := by
                  funext k
                  rw [hk]
                  rcases k with _ | j
                  · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
                  · have hcb : c / b * b = c := div_mul_cancel₀ c hb.ne
                    simp only [Nat.add_sub_cancel]
                    linear_combination (-(((j + 1 : ℕ) : ℝ) * b ^ j)) * hcb
                rw [e]
                have h1 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb1
                have h2 := tendsto_self_mul_const_pow_of_abs_lt_one hb1
                have := ((h1.const_mul a).add (h2.const_mul (c / b))).add_const d
                simpa only [mul_zero, zero_add] using this
              have hmin : ∀ S : Set ℕ, (∃ k, r < h k) → (∀ m ∈ S, r < h m) →
                  (∀ n, r < h n → (∀ j < n, h j ≤ r) → n ∈ S) → EqMin L S := by
                intro S ex hS1 hS2
                classical
                have hn := Nat.find_spec ex
                have hj : ∀ j < Nat.find ex, h j ≤ r := fun j hj => not_lt.mp (Nat.find_min ex hj)
                exact ⟨Nat.find ex, hL _ hn hj, hS2 _ hn hj, fun m hm => Nat.find_min' ex (hS1 m hm)⟩
              have mono_up : ∀ (f : ℕ → ℝ) (i n : ℕ), (∀ m, i ≤ m → m < n → f m ≤ f (m + 1)) →
                  i ≤ n → f i ≤ f n := by
                intro f i n hm hin
                induction n, hin using Nat.le_induction with
                | base => exact le_rfl
                | succ n hin ih => exact le_trans (ih fun m h1 h2 => hm m h1 (Nat.lt_succ_of_lt h2)) (hm n hin (Nat.lt_succ_self n))
              have mono_down : ∀ (f : ℕ → ℝ) (i n : ℕ), (∀ m, i ≤ m → m < n → f (m + 1) ≤ f m) →
                  i ≤ n → f n ≤ f i := by
                intro f i n hm hin
                exact neg_le_neg_iff.mp (mono_up (fun k => - f k) i n (fun m h1 h2 => neg_le_neg (hm m h1 h2)) hin)
              have tail_up : ∀ (f : ℕ → ℝ), Filter.Tendsto f Filter.atTop (nhds d) → ∀ i,
                  (∀ m, i ≤ m → f m ≤ f (m + 1)) → f i ≤ d := by
                intro f hf i hm
                exact ge_of_tendsto hf (Filter.eventually_atTop.mpr
                  ⟨i, fun n hn => mono_up f i n (fun m h1 _ => hm m h1) hn⟩)
              have tail_down : ∀ (f : ℕ → ℝ), Filter.Tendsto f Filter.atTop (nhds d) → ∀ i,
                  (∀ m, i ≤ m → f (m + 1) ≤ f m) → d ≤ f i := by
                intro f hf i hm
                exact le_of_tendsto hf (Filter.eventually_atTop.mpr
                  ⟨i, fun n hn => mono_down f i n (fun m h1 _ => hm m h1) hn⟩)
              have hev : Filter.Tendsto (fun m => h (2 * m)) Filter.atTop (nhds d) :=
                hlim.comp (Filter.tendsto_atTop_mono (fun m => by dsimp only [id]; omega) Filter.tendsto_id)
              have hod : Filter.Tendsto (fun m => h (2 * m + 1)) Filter.atTop (nhds d) :=
                hlim.comp (Filter.tendsto_atTop_mono (fun m => by dsimp only [id]; omega) Filter.tendsto_id)
              have hpe : ∀ m : ℕ, 0 < b ^ (2 * m) := fun m => Even.pow_pos ⟨m, two_mul m⟩ hb.ne
              have hpo : ∀ m : ℕ, b ^ (2 * m + 1) < 0 := fun m => Odd.pow_neg ⟨m, rfl⟩ hb
              have hse : ∀ m : ℕ, b * (h (2 * (m + 1)) - h (2 * m)) =
                  b ^ (2 * m) * (c * (b ^ 2 - 1) * (2 * (m : ℝ) - zFour a b c)) := by
                intro m; rw [show 2 * (m + 1) = 2 * m + 2 from rfl, hstep, Nat.cast_mul, Nat.cast_two]
              have hso : ∀ m : ℕ, b * (h (2 * (m + 1) + 1) - h (2 * m + 1)) =
                  b ^ (2 * m + 1) * (c * (b ^ 2 - 1) * (2 * (m : ℝ) + 1 - zFour a b c)) := by
                intro m; rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, hstep, Nat.cast_add,
                  Nat.cast_mul, Nat.cast_two, Nat.cast_one]
              have hK : 0 < c * (b ^ 2 - 1) := mul_pos_of_neg_of_neg hc hb2'
              have ev_up : ∀ m : ℕ, 2 * (m : ℝ) ≤ zFour a b c → h (2 * m) ≤ h (2 * (m + 1)) := by
                intro m hm
                have h2 := mul_nonpos_of_nonneg_of_nonpos (hpe m).le
                  (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hm))
                exact sub_nonneg.mp (nonneg_of_mul_nonpos_right ((hse m).le.trans h2) hb)
              have ev_down : ∀ m : ℕ, zFour a b c ≤ 2 * (m : ℝ) → h (2 * (m + 1)) ≤ h (2 * m) := by
                intro m hm
                have h2 := mul_nonneg (hpe m).le (mul_nonneg hK.le (sub_nonneg.mpr hm))
                exact sub_nonpos.mp (nonpos_of_mul_nonneg_right (h2.trans (hse m).ge) hb)
              have od_down : ∀ m : ℕ, 2 * (m : ℝ) + 1 ≤ zFour a b c →
                  h (2 * (m + 1) + 1) ≤ h (2 * m + 1) := by
                intro m hm
                have h2 := mul_nonneg_of_nonpos_of_nonpos (hpo m).le
                  (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hm))
                exact sub_nonpos.mp (nonpos_of_mul_nonneg_right (h2.trans (hso m).ge) hb)
              have od_up : ∀ m : ℕ, zFour a b c ≤ 2 * (m : ℝ) + 1 →
                  h (2 * m + 1) ≤ h (2 * (m + 1) + 1) := by
                intro m hm
                have h2 := mul_nonpos_of_nonpos_of_nonneg (hpo m).le (mul_nonneg hK.le (sub_nonneg.mpr hm))
                exact sub_nonneg.mp (nonneg_of_mul_nonpos_right ((hso m).le.trans h2) hb)
              have hcs : ∀ j m : ℕ, j < m → (j : ℝ) + 1 ≤ m := fun j m hj => by
                have := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hj)
                rwa [Nat.cast_succ] at this
              refine ⟨?_, ?_⟩
              · rintro ⟨hz, h0, hN⟩
                refine hmin _ ⟨_, hN⟩ (fun m hm => hm.2.2) (fun n hn hj => ⟨?_, ?_, hn⟩)
                · exact Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact absurd hn (not_lt.mpr h0))
                · by_contra hn1
                  have : 0 ≤ evenFloor (zFour a b c) := by
                    unfold evenFloor
                    have := Int.floor_nonneg.mpr (div_nonneg hz.le zero_le_two)
                    omega
                  exact absurd hN (not_lt.mpr (hj _ (by omega)))
              · intro hcase
                apply hT
                intro k
                rcases hcase with ⟨hz, hmax⟩ | ⟨hz, h0⟩
                · obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le
                    (Int.add_nonneg (Int.floor_nonneg.mpr (div_nonneg hz.le zero_le_two)) zero_le_one)
                  have hMr : (M : ℝ) = (⌊zFour a b c / 2⌋ : ℝ) + 1 := by
                    rw [← Int.cast_natCast, ← hM, Int.cast_add, Int.cast_one]
                  have hF1 := Int.floor_le (zFour a b c / 2)
                  have hF2 := Int.lt_floor_add_one (zFour a b c / 2)
                  have hEN : (evenFloor (zFour a b c) + 2).toNat = 2 * M := by
                    unfold evenFloor
                    rw [show 2 * ⌊zFour a b c / 2⌋ + 2 = ((2 * M : ℕ) : ℤ) by rw [Nat.cast_mul, ← hM]; ring]
                    exact Int.toNat_natCast _
                  rw [hEN] at hmax
                  have hhM : h (2 * M) ≤ r := le_trans (le_max_right _ _) hmax
                  have hup : ∀ j : ℕ, j < M → 2 * (j : ℝ) ≤ zFour a b c := fun j hj => by
                    linarith only [hcs j M hj, hMr, hF1]
                  have hdn : ∀ j : ℕ, M ≤ j → zFour a b c ≤ 2 * (j : ℝ) := fun j hj => by
                    linarith only [(Nat.cast_le (α := ℝ)).mpr hj, hMr, hF2]
                  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
                  · rcases le_total m M with hm | hm
                    · exact le_trans (mono_up (fun m => h (2 * m)) m M (fun j _ hj2 => ev_up j (hup j hj2)) hm) hhM
                    · exact le_trans (mono_down (fun m => h (2 * m)) M m (fun j hj1 _ => ev_down j (hdn j hj1)) hm) hhM
                  · have hh1 : h 1 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
                    have hdM : d ≤ h (2 * M) := tail_down _ hev M (fun j hj1 => ev_down j (hdn j hj1))
                    by_cases hmz : 2 * (m : ℝ) + 1 ≤ zFour a b c
                    · refine le_trans (mono_down (fun m => h (2 * m + 1)) 0 m (fun j _ hj2 => od_down j ?_)
                        (Nat.zero_le _)) hh1
                      linarith only [hcs j m hj2, hmz]
                    · replace hmz := (not_le.mp hmz)
                      refine le_trans (tail_up _ hod m (fun j hj1 => od_up j ?_)) (hdM.trans hhM)
                      linarith only [(Nat.cast_le (α := ℝ)).mpr hj1, hmz]
                · have hd0 : d ≤ h 0 := tail_down _ hev 0 (fun j _ => ev_down j (by
                      linarith only [Nat.cast_nonneg (α := ℝ) j, hz]))
                  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
                  · exact le_trans (mono_down (fun m => h (2 * m)) 0 m (fun j _ _ => ev_down j (by
                      linarith only [Nat.cast_nonneg (α := ℝ) j, hz])) (Nat.zero_le _)) h0
                  · exact le_trans (tail_up _ hod m (fun j _ => od_up j (by
                      linarith only [Nat.cast_nonneg (α := ℝ) j, hz]))) (hd0.trans h0)
            · intro hb hc
              obtain ⟨hb1, hk⟩ := hf
              have hb2 : b ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one b).mpr hb1
              have hb2' : b ^ 2 - 1 < 0 := sub_neg.mpr hb2
              have hcz : c * (b ^ 2 - 1) * zFour a b c = a * b - a * b ^ 3 - 2 * c * b ^ 2 := by
                unfold zFour
                rw [mul_comm]; exact div_mul_cancel₀ _ (mul_ne_zero hc.ne' hb2'.ne)
              have hstep : ∀ k : ℕ, b * (h (k + 2) - h k) =
                  b ^ k * (c * (b ^ 2 - 1) * ((k : ℝ) - zFour a b c)) := by
                intro k
                rw [mul_sub (c * (b ^ 2 - 1)), hcz, hk, hk]
                rcases k with _ | j
                · simp only [Nat.cast_zero, Nat.zero_add, Nat.add_one_sub_one, pow_zero, mul_zero, pow_one,
                    Nat.cast_ofNat, zero_mul, add_zero]; ring
                · simp only [Nat.add_sub_cancel, show j + 1 + 2 - 1 = j + 2 by omega, Nat.cast_add,
                    Nat.cast_one, Nat.cast_ofNat]
                  ring
              have hlim : Filter.Tendsto h Filter.atTop (nhds d) := by
                have e : h = fun k : ℕ => a * b ^ k + (c / b) * ((k : ℝ) * b ^ k) + d := by
                  funext k
                  rw [hk]
                  rcases k with _ | j
                  · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
                  · have hcb : c / b * b = c := div_mul_cancel₀ c hb.ne
                    simp only [Nat.add_sub_cancel]
                    linear_combination (-(((j + 1 : ℕ) : ℝ) * b ^ j)) * hcb
                rw [e]
                have h1 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb1
                have h2 := tendsto_self_mul_const_pow_of_abs_lt_one hb1
                have := ((h1.const_mul a).add (h2.const_mul (c / b))).add_const d
                simpa only [mul_zero, zero_add] using this
              have hmin : ∀ S : Set ℕ, (∃ k, r < h k) → (∀ m ∈ S, r < h m) →
                  (∀ n, r < h n → (∀ j < n, h j ≤ r) → n ∈ S) → EqMin L S := by
                intro S ex hS1 hS2
                classical
                have hn := Nat.find_spec ex
                have hj : ∀ j < Nat.find ex, h j ≤ r := fun j hj => not_lt.mp (Nat.find_min ex hj)
                exact ⟨Nat.find ex, hL _ hn hj, hS2 _ hn hj, fun m hm => Nat.find_min' ex (hS1 m hm)⟩
              have mono_up : ∀ (f : ℕ → ℝ) (i n : ℕ), (∀ m, i ≤ m → m < n → f m ≤ f (m + 1)) →
                  i ≤ n → f i ≤ f n := by
                intro f i n hm hin
                induction n, hin using Nat.le_induction with
                | base => exact le_rfl
                | succ n hin ih => exact le_trans (ih fun m h1 h2 => hm m h1 (Nat.lt_succ_of_lt h2)) (hm n hin (Nat.lt_succ_self n))
              have mono_down : ∀ (f : ℕ → ℝ) (i n : ℕ), (∀ m, i ≤ m → m < n → f (m + 1) ≤ f m) →
                  i ≤ n → f n ≤ f i := by
                intro f i n hm hin
                exact neg_le_neg_iff.mp (mono_up (fun k => - f k) i n (fun m h1 h2 => neg_le_neg (hm m h1 h2)) hin)
              have tail_up : ∀ (f : ℕ → ℝ), Filter.Tendsto f Filter.atTop (nhds d) → ∀ i,
                  (∀ m, i ≤ m → f m ≤ f (m + 1)) → f i ≤ d := by
                intro f hf i hm
                exact ge_of_tendsto hf (Filter.eventually_atTop.mpr
                  ⟨i, fun n hn => mono_up f i n (fun m h1 _ => hm m h1) hn⟩)
              have tail_down : ∀ (f : ℕ → ℝ), Filter.Tendsto f Filter.atTop (nhds d) → ∀ i,
                  (∀ m, i ≤ m → f (m + 1) ≤ f m) → d ≤ f i := by
                intro f hf i hm
                exact le_of_tendsto hf (Filter.eventually_atTop.mpr
                  ⟨i, fun n hn => mono_down f i n (fun m h1 _ => hm m h1) hn⟩)
              have hev : Filter.Tendsto (fun m => h (2 * m)) Filter.atTop (nhds d) :=
                hlim.comp (Filter.tendsto_atTop_mono (fun m => by dsimp only [id]; omega) Filter.tendsto_id)
              have hod : Filter.Tendsto (fun m => h (2 * m + 1)) Filter.atTop (nhds d) :=
                hlim.comp (Filter.tendsto_atTop_mono (fun m => by dsimp only [id]; omega) Filter.tendsto_id)
              have hpe : ∀ m : ℕ, 0 < b ^ (2 * m) := fun m => Even.pow_pos ⟨m, two_mul m⟩ hb.ne
              have hpo : ∀ m : ℕ, b ^ (2 * m + 1) < 0 := fun m => Odd.pow_neg ⟨m, rfl⟩ hb
              have hse : ∀ m : ℕ, b * (h (2 * (m + 1)) - h (2 * m)) =
                  b ^ (2 * m) * (c * (b ^ 2 - 1) * (2 * (m : ℝ) - zFour a b c)) := by
                intro m; rw [show 2 * (m + 1) = 2 * m + 2 from rfl, hstep, Nat.cast_mul, Nat.cast_two]
              have hso : ∀ m : ℕ, b * (h (2 * (m + 1) + 1) - h (2 * m + 1)) =
                  b ^ (2 * m + 1) * (c * (b ^ 2 - 1) * (2 * (m : ℝ) + 1 - zFour a b c)) := by
                intro m; rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, hstep, Nat.cast_add,
                  Nat.cast_mul, Nat.cast_two, Nat.cast_one]
              have hK : c * (b ^ 2 - 1) < 0 := mul_neg_of_pos_of_neg hc hb2'
              have ev_down : ∀ m : ℕ, 2 * (m : ℝ) ≤ zFour a b c → h (2 * (m + 1)) ≤ h (2 * m) := by
                intro m hm
                have h2 := mul_nonneg (hpe m).le (mul_nonneg_of_nonpos_of_nonpos hK.le (sub_nonpos.mpr hm))
                exact sub_nonpos.mp (nonpos_of_mul_nonneg_right (h2.trans (hse m).ge) hb)
              have ev_up : ∀ m : ℕ, zFour a b c ≤ 2 * (m : ℝ) → h (2 * m) ≤ h (2 * (m + 1)) := by
                intro m hm
                have h2 := mul_nonpos_of_nonneg_of_nonpos (hpe m).le
                  (mul_nonpos_of_nonpos_of_nonneg hK.le (sub_nonneg.mpr hm))
                exact sub_nonneg.mp (nonneg_of_mul_nonpos_right ((hse m).le.trans h2) hb)
              have od_up : ∀ m : ℕ, 2 * (m : ℝ) + 1 ≤ zFour a b c →
                  h (2 * m + 1) ≤ h (2 * (m + 1) + 1) := by
                intro m hm
                have h2 := mul_nonpos_of_nonpos_of_nonneg (hpo m).le
                  (mul_nonneg_of_nonpos_of_nonpos hK.le (sub_nonpos.mpr hm))
                exact sub_nonneg.mp (nonneg_of_mul_nonpos_right ((hso m).le.trans h2) hb)
              have od_down : ∀ m : ℕ, zFour a b c ≤ 2 * (m : ℝ) + 1 →
                  h (2 * (m + 1) + 1) ≤ h (2 * m + 1) := by
                intro m hm
                have h2 := mul_nonneg_of_nonpos_of_nonpos (hpo m).le
                  (mul_nonpos_of_nonpos_of_nonneg hK.le (sub_nonneg.mpr hm))
                exact sub_nonpos.mp (nonpos_of_mul_nonneg_right (h2.trans (hso m).ge) hb)
              have hcs : ∀ j m : ℕ, j < m → (j : ℝ) + 1 ≤ m := fun j m hj => by
                have := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hj)
                rwa [Nat.cast_succ] at this
              have hevb : ∀ m : ℕ, h (2 * m) ≤ max (h 0) d := by
                intro m
                by_cases hmz : zFour a b c ≤ 2 * (m : ℝ)
                · refine le_trans (tail_up _ hev m (fun j hj1 => ev_up j ?_)) (le_max_right _ _)
                  linarith only [(Nat.cast_le (α := ℝ)).mpr hj1, hmz]
                · replace hmz := not_le.mp hmz
                  refine le_trans (mono_down (fun m => h (2 * m)) 0 m (fun j _ hj2 => ev_down j ?_)
                    (Nat.zero_le _)) (le_max_left _ _)
                  linarith only [hcs j m hj2, hmz]
              refine ⟨?_, ?_⟩
              · rintro ⟨hz, h0, hN⟩
                refine hmin _ ⟨_, hN⟩ (fun m hm => hm.2.2) (fun n hn hj => ⟨?_, ?_, hn⟩)
                · exact Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact absurd hn (not_lt.mpr h0))
                · by_contra hn1
                  have : 0 ≤ oddFloor (zFour a b c) := by
                    unfold oddFloor
                    have := Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hz.le) zero_le_two)
                    omega
                  exact absurd hN (not_lt.mpr (hj _ (by omega)))
              · intro hcase
                apply hT
                intro k
                rcases hcase with ⟨hz, hmax⟩ | ⟨hz, hmax⟩
                · have h0 : h 0 ≤ r := le_trans (le_max_left _ _) hmax
                  have h1 : h 1 ≤ r := le_trans (le_max_right _ _) hmax
                  have hd1 : d ≤ h 1 := tail_down _ hod 0 (fun j _ => od_down j (by
                      linarith only [Nat.cast_nonneg (α := ℝ) j, hz]))
                  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
                  · exact le_trans (hevb m) (max_le h0 (hd1.trans h1))
                  · exact le_trans (mono_down (fun m => h (2 * m + 1)) 0 m (fun j _ _ => od_down j (by
                      linarith only [Nat.cast_nonneg (α := ℝ) j, hz])) (Nat.zero_le _)) h1
                · obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le (Int.add_nonneg
                    (Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hz.le) zero_le_two)) zero_le_one)
                  have hMr : (M : ℝ) = (⌊(zFour a b c - 1) / 2⌋ : ℝ) + 1 := by
                    rw [← Int.cast_natCast, ← hM, Int.cast_add, Int.cast_one]
                  have hF1 := Int.floor_le ((zFour a b c - 1) / 2)
                  have hF2 := Int.lt_floor_add_one ((zFour a b c - 1) / 2)
                  have hON : (oddFloor (zFour a b c) + 2).toNat = 2 * M + 1 := by
                    unfold oddFloor
                    rw [show 2 * ⌊(zFour a b c - 1) / 2⌋ + 1 + 2 = ((2 * M + 1 : ℕ) : ℤ) by
                      rw [Nat.cast_add, Nat.cast_mul, ← hM]; ring]
                    exact Int.toNat_natCast _
                  rw [hON] at hmax
                  have h0 : h 0 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
                  have hhM : h (2 * M + 1) ≤ r := le_trans (le_max_right _ _) hmax
                  have hdn : ∀ j : ℕ, M ≤ j → zFour a b c ≤ 2 * (j : ℝ) + 1 := fun j hj => by
                    linarith only [(Nat.cast_le (α := ℝ)).mpr hj, hMr, hF2]
                  have hdM : d ≤ h (2 * M + 1) := tail_down _ hod M (fun j hj1 => od_down j (hdn j hj1))
                  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
                  · exact le_trans (hevb m) (max_le h0 (hdM.trans hhM))
                  · rcases le_total m M with hm | hm
                    · refine le_trans (mono_up (fun m => h (2 * m + 1)) m M (fun j _ hj2 => od_up j ?_) hm) hhM
                      linarith only [hcs j M hj2, hMr, hF1]
                    · exact le_trans (mono_down (fun m => h (2 * m + 1)) M m
                        (fun j hj1 _ => od_down j (hdn j hj1)) hm) hhM
            · intro _
              obtain ⟨hb1, hk⟩ := hf
              have hb1' : b < 1 := (abs_lt.mp hb1).2
              have hb1'' : -1 < b := (abs_lt.mp hb1).1
              refine ⟨?_, ?_, ?_⟩
              · intro hc hb ha
                have hh : ∀ k : ℕ, h k = a * b ^ k + d := by intro k; rw [hk, hc]; ring
                refine ⟨?_, ?_⟩
                · rintro ⟨hm, hrd⟩
                  have h0 : h 0 ≤ r := le_trans (le_max_left _ _) hm
                  rw [hh 0, pow_zero, mul_one] at h0
                  set x := (d - r) / -a with hx
                  have hna : 0 < -a := neg_pos.mpr ha
                  have hxpos : 0 < x := div_pos (sub_pos.mpr hrd) hna
                  have hx1 : x ≤ 1 := by rw [hx, div_le_one hna]; linarith only [h0]
                  have hlogb : Real.log b < 0 := Real.log_neg hb hb1'
                  set t := Real.logb b x with ht
                  have ht' : t = Real.log x / Real.log b := rfl
                  have ht0 : 0 ≤ t := by
                    rw [ht']; exact div_nonneg_of_nonpos (Real.log_nonpos hxpos.le hx1) hlogb.le
                  have crit : ∀ k : ℕ, r < h k ↔ t < (k:ℝ) := by
                    intro k
                    rw [hh k, ht', div_lt_iff_of_neg hlogb, ← Real.log_pow,
                      Real.log_lt_log_iff (pow_pos hb k) hxpos, hx, lt_div_iff₀ hna]
                    constructor <;> intro h' <;> linarith only [h']
                  have hfl : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht0
                  refine ⟨(⌊t⌋ + 1).toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
                  apply hL
                  · rw [crit]
                    have e : (((⌊t⌋ + 1).toNat : ℕ) : ℝ) = ((⌊t⌋ + 1 : ℤ) : ℝ) := by
                      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
                    rw [e]; push_cast; exact Int.lt_floor_add_one t
                  · intro j hj
                    have hj' : (j:ℤ) ≤ ⌊t⌋ := by omega
                    have hjt : (j:ℝ) ≤ t := by exact_mod_cast Int.le_floor.mp hj'
                    exact not_lt.mp (fun h' => absurd ((crit j).mp h') (not_lt.mpr hjt))
                · intro hm
                  apply hT
                  intro k
                  rw [hh k]
                  have h1 : a * b ^ k < 0 := mul_neg_of_neg_of_pos ha (pow_pos hb k)
                  have h2 : d ≤ r := le_trans (le_max_right _ _) hm
                  linarith only [h1, h2]
              · intro hc hab hm
                have hh : ∀ k : ℕ, h k = a * b ^ k + d := by intro k; rw [hk, hc]; ring
                apply hT
                have hM : ∀ k, h k ≤ max (max (h 0) (h 1)) (h 2) := by
                  intro k
                  have hM0 : h 0 ≤ max (max (h 0) (h 1)) (h 2) := le_trans (le_max_left _ _) (le_max_left _ _)
                  have hM1 : h 1 ≤ max (max (h 0) (h 1)) (h 2) := le_trans (le_max_right _ _) (le_max_left _ _)
                  have hM2 : h 2 ≤ max (max (h 0) (h 1)) (h 2) := le_max_right _ _
                  by_cases hb : b ≤ 0
                  · have hb2 : b ^ 2 ≤ 1 := ((sq_lt_one_iff_abs_lt_one b).mpr hb1).le
                    have hb2' : 0 ≤ b ^ 2 := sq_nonneg b
                    have hdM : d ≤ max (max (h 0) (h 1)) (h 2) := by
                      by_cases ha : 0 ≤ a
                      · refine le_trans ?_ hM2
                        rw [hh 2]; exact le_add_of_nonneg_left (mul_nonneg ha hb2')
                      · refine le_trans ?_ hM1
                        rw [hh 1, pow_one]
                        exact le_add_of_nonneg_left (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha) hb)
                    have hu : ∀ j : ℕ, 0 ≤ (b ^ 2) ^ j ∧ (b ^ 2) ^ j ≤ 1 :=
                      fun j => ⟨pow_nonneg hb2' _, pow_le_one₀ hb2' hb2⟩
                    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
                    · rcases m with _ | j
                      · exact hM0
                      · have e : h (2 * (j+1)) = (a * b ^ 2) * (b ^ 2) ^ j + d := by
                          rw [hh]; ring
                        rw [e]
                        rcases le_total 0 (a * b ^ 2) with hy | hy
                        · refine le_trans ?_ hM2
                          rw [hh 2]; exact (add_le_add_iff_right d).mpr (mul_le_of_le_one_right hy (hu j).2)
                        · refine le_trans ?_ hdM
                          exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hy (hu j).1)
                    · have e : h (2 * m + 1) = (a * b) * (b ^ 2) ^ m + d := by
                        rw [hh]; ring
                      rw [e]
                      rcases le_total 0 (a * b) with hy | hy
                      · refine le_trans ?_ hM1
                        rw [hh 1, pow_one]; exact (add_le_add_iff_right d).mpr (mul_le_of_le_one_right hy (hu m).2)
                      · refine le_trans ?_ hdM
                        exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hy (hu m).1)
                  · have hb' : 0 < b := lt_of_not_ge hb
                    have ha : 0 ≤ a := hab.elim (fun h' => absurd h' hb) id
                    refine le_trans ?_ hM0
                    rw [hh k, hh 0, pow_zero, mul_one]
                    exact (add_le_add_iff_right d).mpr (mul_le_of_le_one_right ha (pow_le_one₀ hb'.le hb1'.le))
                exact fun k => le_trans (hM k) hm
              · intro hb hm
                apply hT
                intro k
                match k with
                | 0 => exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
                | 1 => exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
                | j + 2 =>
                  have e : h (j + 2) = h 2 := by
                    rw [hk, hk, hb]
                    have : j + 2 - 1 = j + 1 := by omega
                    rw [this, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _),
                      zero_pow two_ne_zero, show 2 - 1 = 1 from rfl, pow_one]
                    simp only [mul_zero]
                  rw [e]; exact le_trans (le_max_right _ _) hm
          have hC : ∀ a' A θ b' c' : ℝ, IsComplexForm h a' A θ b' c' → 0 < a' →
              ComplexCases h r L a' A θ b' c' := by
            clear hDiag hJ
            intro a' A θ b' c' hf ha
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro hd
              obtain ⟨-, ⟨hA0, hA1⟩, -, -, hk⟩ := hf
              have key : ∀ k : ℕ, Real.logb A ((r - c') / a') ≤ (k : ℝ) → h k ≤ r := by
                intro k hk'
                have h1 : A ^ k ≤ (r - c') / a' := by
                  have := Real.rpow_le_rpow_of_exponent_ge hA0 hA1.le hk'
                  rwa [Real.rpow_logb hA0 hA1.ne hd, Real.rpow_natCast] at this
                have hs := Real.sin_le_one ((k : ℝ) * θ + b')
                have hAk : 0 < A ^ k := pow_pos hA0 k
                have h2 : A ^ k * Real.sin ((k : ℝ) * θ + b') ≤ (r - c') / a' := by nlinarith
                rw [hk k]
                rw [le_div_iff₀ ha] at h2
                nlinarith
              have key2 : ∀ k : ℕ, ⌈Real.logb A ((r - c') / a')⌉ ≤ (k : ℤ) → h k ≤ r := by
                intro k hk'
                apply key
                have := Int.ceil_le.mp hk'
                exact_mod_cast this
              constructor
              · rintro ⟨-, k0, hk0, hr0⟩
                classical
                have ex : ∃ k, r < h k := ⟨k0, hr0⟩
                have hn : r < h (Nat.find ex) := Nat.find_spec ex
                have hmin : ∀ j < Nat.find ex, h j ≤ r := fun j hj => not_lt.mp (Nat.find_min ex hj)
                refine ⟨Nat.find ex, hL _ hn hmin, ⟨⟨Nat.zero_le _, ?_, hn⟩, ?_⟩⟩
                · have : Nat.find ex ≤ k0 := Nat.find_min' ex hr0
                  omega
                · rintro j ⟨-, -, hj⟩
                  exact Nat.find_min' ex hj
              · intro hc
                apply hT
                intro k
                by_cases hkm : (k : ℤ) < ⌈Real.logb A ((r - c') / a')⌉
                · rcases hc with h1 | ⟨-, h2⟩
                  · exfalso
                    have : ⌈Real.logb A ((r - c') / a')⌉ ≤ 0 := Int.ceil_le.mpr (by simpa using h1)
                    omega
                  · exact h2 k hkm
                · exact key2 k (not_lt.mp hkm)
            · intro hd
              obtain ⟨-, ⟨hA0, hA1⟩, -, -, hk⟩ := hf
              classical
              obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (show 0 < -((r - c') / a') by linarith) hA1
              have hr0 : r < h k0 := by
                rw [hk k0]
                have hs := Real.neg_one_le_sin ((k0 : ℝ) * θ + b')
                have hAk : 0 < A ^ k0 := pow_pos hA0 k0
                have h2 : (r - c') / a' < A ^ k0 * Real.sin ((k0 : ℝ) * θ + b') := by nlinarith
                rw [div_lt_iff₀ ha] at h2
                nlinarith
              have ex : ∃ k, r < h k := ⟨k0, hr0⟩
              have hn : r < h (Nat.find ex) := Nat.find_spec ex
              have hmin : ∀ j < Nat.find ex, h j ≤ r := fun j hj => not_lt.mp (Nat.find_min ex hj)
              refine ⟨Nat.find ex, hL _ hn hmin, ⟨⟨Nat.zero_le _, hn⟩, ?_⟩⟩
              rintro j ⟨-, hj⟩
              exact Nat.find_min' ex hj
            · intro hd hb
              obtain ⟨-, ⟨hA0, hA1⟩, ⟨hθ0, hθ1⟩, ⟨hb0, hb1⟩, hk⟩ := hf
              have hrc : r = c' := by
                rcases div_eq_zero_iff.mp hd with h1 | h1
                · linarith
                · linarith
              have hpos : ∀ k : ℕ, r < h k ↔ 0 < Real.sin ((k : ℝ) * θ + b') := by
                intro k
                rw [hk k, hrc]
                have hc : 0 < a' * A ^ k := mul_pos ha (pow_pos hA0 k)
                constructor
                · intro h1
                  exact (mul_pos_iff_of_pos_left hc).mp (by linarith)
                · intro h1
                  have := mul_pos hc h1
                  linarith
              have hle : ∀ k : ℕ, Real.sin ((k : ℝ) * θ + b') ≤ 0 → h k ≤ r :=
                fun k hs => not_lt.mp (fun h1 => absurd ((hpos k).mp h1) (not_lt.mpr hs))
              have sneg : ∀ y : ℝ, Real.pi < y → y < 2 * Real.pi → Real.sin y < 0 := by
                intro y h1 h2
                rw [← Real.sin_sub_two_pi]
                exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
              have snp : ∀ y : ℝ, Real.pi ≤ y → y ≤ 2 * Real.pi → Real.sin y ≤ 0 := by
                intro y h1 h2
                have : Real.sin ((y - Real.pi) + Real.pi) = - Real.sin (y - Real.pi) := Real.sin_add_pi _
                rw [sub_add_cancel] at this
                rw [this]
                have := Real.sin_nonneg_of_nonneg_of_le_pi (x := y - Real.pi) (by linarith) (by linarith)
                linarith
              have h0 := (hpos 0).mpr (by simpa using Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)
              have := hL 0 h0 (fun j hj => absurd hj (Nat.not_lt_zero _))
              simpa using this
            · intro hd hθπ hb
              obtain ⟨-, ⟨hA0, hA1⟩, ⟨hθ0, hθ1⟩, ⟨hb0, hb1⟩, hk⟩ := hf
              have hrc : r = c' := by
                rcases div_eq_zero_iff.mp hd with h1 | h1
                · linarith
                · linarith
              have hpos : ∀ k : ℕ, r < h k ↔ 0 < Real.sin ((k : ℝ) * θ + b') := by
                intro k
                rw [hk k, hrc]
                have hc : 0 < a' * A ^ k := mul_pos ha (pow_pos hA0 k)
                constructor
                · intro h1
                  exact (mul_pos_iff_of_pos_left hc).mp (by linarith)
                · intro h1
                  have := mul_pos hc h1
                  linarith
              have hle : ∀ k : ℕ, Real.sin ((k : ℝ) * θ + b') ≤ 0 → h k ≤ r :=
                fun k hs => not_lt.mp (fun h1 => absurd ((hpos k).mp h1) (not_lt.mpr hs))
              have sneg : ∀ y : ℝ, Real.pi < y → y < 2 * Real.pi → Real.sin y < 0 := by
                intro y h1 h2
                rw [← Real.sin_sub_two_pi]
                exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
              have snp : ∀ y : ℝ, Real.pi ≤ y → y ≤ 2 * Real.pi → Real.sin y ≤ 0 := by
                intro y h1 h2
                have : Real.sin ((y - Real.pi) + Real.pi) = - Real.sin (y - Real.pi) := Real.sin_add_pi _
                rw [sub_add_cancel] at this
                rw [this]
                have := Real.sin_nonneg_of_nonneg_of_le_pi (x := y - Real.pi) (by linarith) (by linarith)
                linarith
              apply hT
              intro k
              apply hle
              rw [hθπ]
              rcases hb with hb | hb
              · rw [hb, add_zero, Real.sin_nat_mul_pi]
              · rw [hb, Real.sin_add_pi, Real.sin_nat_mul_pi, neg_zero]
            · intro hd hθπ hb
              obtain ⟨-, ⟨hA0, -⟩, ⟨hθ0, hθ1⟩, ⟨hb0, hb1⟩, hk⟩ := hf
              have hrc : r = c' := by
                rcases div_eq_zero_iff.mp hd with h1 | h1
                · exact sub_eq_zero.mp h1
                · exact absurd h1 ha.ne'
              have hpos : ∀ k : ℕ, r < h k ↔ 0 < Real.sin ((k : ℝ) * θ + b') := fun k => by
                rw [hk k, hrc, lt_add_iff_pos_left, mul_pos_iff_of_pos_left (mul_pos ha (pow_pos hA0 k))]
              have hle : ∀ k : ℕ, Real.sin ((k : ℝ) * θ + b') ≤ 0 → h k ≤ r :=
                fun k hs => not_lt.mp (fun h1 => absurd ((hpos k).mp h1) (not_lt.mpr hs))
              subst hb
              rcases lt_or_gt_of_ne hθπ with hlt | hgt
              · have hp : 0 < 2 * Real.pi - θ := by linarith only [hlt, Real.pi_pos]
                have hfl : ⌊Real.pi / (2 * Real.pi - θ)⌋ = 0 := by
                  rw [Int.floor_eq_zero_iff]
                  exact ⟨le_of_lt (div_pos Real.pi_pos hp), (div_lt_one hp).mpr (by linarith only [hlt])⟩
                refine ⟨1, hL 1 ((hpos 1).mpr ?_) ?_, by rw [hfl]; rfl⟩
                · rw [Nat.cast_one, one_mul, add_zero]; exact Real.sin_pos_of_pos_of_lt_pi hθ0 hlt
                · intro j hj
                  obtain rfl : j = 0 := by omega
                  apply hle
                  rw [Nat.cast_zero, zero_mul, add_zero, Real.sin_zero]
              · have hφ : 0 < 2 * Real.pi - θ := by linarith only [hθ1]
                have hφ' : 2 * Real.pi - θ < Real.pi := by linarith only [hgt]
                obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
                  (Int.floor_nonneg.mpr (div_pos Real.pi_pos hφ).le)
                have hm1 : (m : ℝ) * (2 * Real.pi - θ) ≤ Real.pi := by
                  have := Int.floor_le (Real.pi / (2 * Real.pi - θ))
                  rw [hm, Int.cast_natCast] at this; exact (le_div_iff₀ hφ).mp this
                have hm2 : Real.pi < ((m : ℝ) + 1) * (2 * Real.pi - θ) := by
                  have := Int.lt_floor_add_one (Real.pi / (2 * Real.pi - θ))
                  rw [hm, Int.cast_natCast] at this; exact (div_lt_iff₀ hφ).mp this
                have hsinθ : ∀ k : ℕ, Real.sin ((k : ℝ) * θ + 0) = - Real.sin (k * (2 * Real.pi - θ)) := by
                  intro k
                  rw [add_zero, ← Real.sin_nat_mul_two_pi_sub]
                  congr 1
                  ring
                refine ⟨m + 1, hL (m + 1) ((hpos _).mpr ?_) ?_, by rw [hm]; exact Nat.cast_succ m⟩
                · rw [hsinθ, Nat.cast_succ, neg_pos, ← Real.sin_sub_two_pi]
                  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith only [hm1, hφ']) (by linarith only [hm2])
                · intro j hj
                  apply hle
                  rw [hsinθ, neg_nonpos]
                  have hj' : (j : ℝ) ≤ m := by exact_mod_cast (by omega : j ≤ m)
                  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg j) hφ.le)
                    (le_trans (mul_le_mul_of_nonneg_right hj' hφ.le) hm1)
            · intro hd hθπ hb
              obtain ⟨-, ⟨hA0, -⟩, ⟨hθ0, hθ1⟩, ⟨hb0, hb1⟩, hk⟩ := hf
              have hrc : r = c' := by
                rcases div_eq_zero_iff.mp hd with h1 | h1
                · exact sub_eq_zero.mp h1
                · exact absurd h1 ha.ne'
              have hpos : ∀ k : ℕ, r < h k ↔ 0 < Real.sin ((k : ℝ) * θ + b') := fun k => by
                rw [hk k, hrc, lt_add_iff_pos_left, mul_pos_iff_of_pos_left (mul_pos ha (pow_pos hA0 k))]
              have hle : ∀ k : ℕ, Real.sin ((k : ℝ) * θ + b') ≤ 0 → h k ≤ r :=
                fun k hs => not_lt.mp (fun h1 => absurd ((hpos k).mp h1) (not_lt.mpr hs))
              subst hb
              have hsinθ : ∀ k : ℕ, Real.sin ((k : ℝ) * θ + Real.pi) = - Real.sin (k * θ) :=
                fun k => Real.sin_add_pi _
              rcases lt_or_gt_of_ne hθπ with hlt | hgt
              · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
                  (Int.floor_nonneg.mpr (div_pos Real.pi_pos hθ0).le)
                have hm1 : (m : ℝ) * θ ≤ Real.pi := by
                  have := Int.floor_le (Real.pi / θ)
                  rw [hm, Int.cast_natCast] at this; exact (le_div_iff₀ hθ0).mp this
                have hm2 : Real.pi < ((m : ℝ) + 1) * θ := by
                  have := Int.lt_floor_add_one (Real.pi / θ)
                  rw [hm, Int.cast_natCast] at this; exact (div_lt_iff₀ hθ0).mp this
                refine ⟨m + 1, hL (m + 1) ((hpos _).mpr ?_) ?_, by rw [hm]; exact Nat.cast_succ m⟩
                · rw [hsinθ, Nat.cast_succ, neg_pos, ← Real.sin_sub_two_pi]
                  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith only [hm1, hlt]) (by linarith only [hm2])
                · intro j hj
                  apply hle
                  rw [hsinθ, neg_nonpos]
                  have hj' : (j : ℝ) ≤ m := by exact_mod_cast (by omega : j ≤ m)
                  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg j) hθ0.le)
                    (le_trans (mul_le_mul_of_nonneg_right hj' hθ0.le) hm1)
              · have hfl : ⌊Real.pi / θ⌋ = 0 := by
                  rw [Int.floor_eq_zero_iff]
                  exact ⟨le_of_lt (div_pos Real.pi_pos hθ0), (div_lt_one hθ0).mpr hgt⟩
                refine ⟨1, hL 1 ((hpos 1).mpr ?_) ?_, by rw [hfl]; rfl⟩
                · rw [hsinθ, Nat.cast_one, one_mul, neg_pos, ← Real.sin_sub_two_pi]
                  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith only [hθ1]) (by linarith only [hgt])
                · intro j hj
                  obtain rfl : j = 0 := by omega
                  apply hle
                  rw [hsinθ, Nat.cast_zero, zero_mul, Real.sin_zero, neg_zero]
            · intro hd hθ hb
              obtain ⟨-, ⟨hA0, -⟩, ⟨hθ0, hθ1⟩, ⟨hb0, hb1⟩, hk⟩ := hf
              have hrc : r = c' := by
                rcases div_eq_zero_iff.mp hd with h1 | h1
                · exact sub_eq_zero.mp h1
                · exact absurd h1 ha.ne'
              have hpos : ∀ k : ℕ, r < h k ↔ 0 < Real.sin ((k : ℝ) * θ + b') := fun k => by
                rw [hk k, hrc, lt_add_iff_pos_left, mul_pos_iff_of_pos_left (mul_pos ha (pow_pos hA0 k))]
              have hle : ∀ k : ℕ, Real.sin ((k : ℝ) * θ + b') ≤ 0 → h k ≤ r :=
                fun k hs => not_lt.mp (fun h1 => absurd ((hpos k).mp h1) (not_lt.mpr hs))
              obtain ⟨hθa, hθb⟩ := hθ
              obtain ⟨hba, hbb⟩ := hb
              have hp : 0 < 2 * Real.pi - b' := by linarith only [hbb]
              obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr (div_pos hp hθ0).le)
              have hm1 : (m : ℝ) * θ ≤ 2 * Real.pi - b' := by
                have := Int.floor_le ((2 * Real.pi - b') / θ)
                rw [hm, Int.cast_natCast] at this; exact (le_div_iff₀ hθ0).mp this
              have hm2 : 2 * Real.pi - b' < ((m : ℝ) + 1) * θ := by
                have := Int.lt_floor_add_one ((2 * Real.pi - b') / θ)
                rw [hm, Int.cast_natCast] at this; exact (div_lt_iff₀ hθ0).mp this
              have hup : ((m : ℝ) + 1) * θ + b' < 3 * Real.pi := by
                rcases lt_or_eq_of_le hθb with hlt | heq
                · linarith only [hm1, hlt]
                · subst heq
                  have hm0 : (m : ℝ) < 1 := (mul_lt_iff_lt_one_left Real.pi_pos).mp
                    (by linarith only [hm1, hba])
                  have : m = 0 := by
                    have : m < 1 := by exact_mod_cast hm0
                    omega
                  subst this
                  rw [Nat.cast_zero, zero_add, one_mul]
                  linarith only [hbb]
              refine ⟨m + 1, hL (m + 1) ((hpos _).mpr ?_) ?_, by rw [hm]; exact Nat.cast_succ m⟩
              · rw [Nat.cast_succ, ← Real.sin_sub_two_pi]
                exact Real.sin_pos_of_pos_of_lt_pi (by linarith only [hm2]) (by linarith only [hup])
              · intro j hj
                apply hle
                have hj' : (j : ℝ) ≤ m := by exact_mod_cast (by omega : j ≤ m)
                have hjm := mul_le_mul_of_nonneg_right hj' hθ0.le
                have hj0 : (0 : ℝ) ≤ j * θ := mul_nonneg (Nat.cast_nonneg j) hθ0.le
                have e1 := Real.sin_sub_pi ((j : ℝ) * θ + b')
                have e2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := (j : ℝ) * θ + b' - Real.pi)
                  (by linarith only [hj0, hba]) (by linarith only [hjm, hm1])
                linarith only [e1, e2]
            · intro hd hθ hb
              obtain ⟨-, ⟨hA0, -⟩, ⟨hθ0, hθ1⟩, ⟨hb0, hb1⟩, hk⟩ := hf
              have hrc : r = c' := by
                rcases div_eq_zero_iff.mp hd with h1 | h1
                · exact sub_eq_zero.mp h1
                · exact absurd h1 ha.ne'
              have hpos : ∀ k : ℕ, r < h k ↔ 0 < Real.sin ((k : ℝ) * θ + b') := fun k => by
                rw [hk k, hrc, lt_add_iff_pos_left, mul_pos_iff_of_pos_left (mul_pos ha (pow_pos hA0 k))]
              have hle : ∀ k : ℕ, Real.sin ((k : ℝ) * θ + b') ≤ 0 → h k ≤ r :=
                fun k hs => not_lt.mp (fun h1 => absurd ((hpos k).mp h1) (not_lt.mpr hs))
              obtain ⟨hθa, hθb⟩ := hθ
              obtain ⟨hba, hbb⟩ := hb
              have hφ : 0 < 2 * Real.pi - θ := by linarith only [hθb]
              have hφ' : 2 * Real.pi - θ < Real.pi := by linarith only [hθa]
              have hp : 0 < b' - Real.pi := by linarith only [hba]
              obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr (div_pos hp hφ).le)
              have hm1 : (m : ℝ) * (2 * Real.pi - θ) ≤ b' - Real.pi := by
                have := Int.floor_le ((b' - Real.pi) / (2 * Real.pi - θ))
                rw [hm, Int.cast_natCast] at this; exact (le_div_iff₀ hφ).mp this
              have hm2 : b' - Real.pi < ((m : ℝ) + 1) * (2 * Real.pi - θ) := by
                have := Int.lt_floor_add_one ((b' - Real.pi) / (2 * Real.pi - θ))
                rw [hm, Int.cast_natCast] at this; exact (div_lt_iff₀ hφ).mp this
              have hsinθ : ∀ k : ℕ, Real.sin ((k : ℝ) * θ + b') =
                  Real.sin (b' - k * (2 * Real.pi - θ)) := by
                intro k
                rw [← Real.sin_add_nat_mul_two_pi (b' - k * (2 * Real.pi - θ)) k]
                congr 1
                ring
              refine ⟨m + 1, hL (m + 1) ((hpos _).mpr ?_) ?_, by rw [hm]; exact Nat.cast_succ m⟩
              · rw [hsinθ, Nat.cast_succ]
                exact Real.sin_pos_of_pos_of_lt_pi (by linarith only [hm1, hφ']) (by linarith only [hm2])
              · intro j hj
                apply hle
                rw [hsinθ]
                have hj' : (j : ℝ) ≤ m := by exact_mod_cast (by omega : j ≤ m)
                have hjm := mul_le_mul_of_nonneg_right hj' hφ.le
                have hj0 : (0 : ℝ) ≤ j * (2 * Real.pi - θ) := mul_nonneg (Nat.cast_nonneg j) hφ.le
                have e1 := Real.sin_sub_pi (b' - j * (2 * Real.pi - θ))
                have e2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := b' - j * (2 * Real.pi - θ) - Real.pi)
                  (by linarith only [hjm, hm1]) (by linarith only [hj0, hbb])
                linarith only [e1, e2]
          refine ⟨?_, ?_, hJ, ?_⟩
          · have hInit : InitialCases h r L := by
              refine ⟨?_, ?_, ?_⟩
              · intro h0
                simpa using hL 0 h0 (fun j hj => absurd hj (Nat.not_lt_zero _))
              · intro h1 h0
                simpa using hL 1 h1 (fun j hj => by interval_cases j; exact h0)
              · intro h2 hm
                have h0 : h 0 ≤ r := le_trans (le_max_left _ _) hm
                have h1 : h 1 ≤ r := le_trans (le_max_right _ _) hm
                simpa using hL 2 h2 (fun j hj => by interval_cases j <;> assumption)
            exact hInit
          · have hList : ∀ a₁ b₁ a₂ b₂ : ℝ, IsListed a₁ b₁ a₂ b₂ ∨ IsListed a₂ b₂ a₁ b₁ := by
              clear hDiag hJ hC hL hT
              intro a₁ b₁ a₂ b₂
              unfold IsListed
              rcases eq_or_ne (a₁ * b₁) 0 with h1 | h1
              · left
                by_cases hc : 0 < b₂ ∧ a₂ < 0
                · exact Or.inr (Or.inr (Or.inl ⟨h1, hc⟩))
                · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, ?_⟩)))
                  rcases le_or_gt b₂ 0 with hb | hb
                  · exact Or.inl hb
                  · exact Or.inr (le_of_not_gt (fun ha => hc ⟨hb, ha⟩))
              rcases eq_or_ne (a₂ * b₂) 0 with h2 | h2
              · left
                by_cases hc : 0 < b₁ ∧ a₁ < 0
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hc⟩))))
                · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, ?_⟩)))))
                  rcases le_or_gt b₁ 0 with hb | hb
                  · exact Or.inl hb
                  · exact Or.inr (le_of_not_gt (fun ha => hc ⟨hb, ha⟩))
              have ha1 : a₁ ≠ 0 := fun h => h1 (by rw [h]; ring)
              have hb1 : b₁ ≠ 0 := fun h => h1 (by rw [h]; ring)
              have ha2 : a₂ ≠ 0 := fun h => h2 (by rw [h]; ring)
              have hb2 : b₂ ≠ 0 := fun h => h2 (by rw [h]; ring)
              rcases eq_or_ne b₁ b₂ with he | hne
              · left
                by_cases hc : 0 < b₁ ∧ a₁ + a₂ < 0
                · exact Or.inl ⟨he, hb1, hc⟩
                · refine Or.inr (Or.inl ⟨he, hb1, ?_⟩)
                  rcases lt_or_ge b₁ 0 with hb | hb
                  · exact Or.inl hb
                  · exact Or.inr (le_of_not_gt (fun ha => hc ⟨lt_of_le_of_ne hb (Ne.symm hb1), ha⟩))
              rcases lt_or_gt_of_ne ha1 with sa1 | sa1
              · rcases lt_or_gt_of_ne ha2 with sa2 | sa2
                · rcases lt_or_gt_of_ne hb1 with sb1 | sb1
                  · rcases lt_or_gt_of_ne hb2 with sb2 | sb2
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨sa2, sb1, sb2, sa1⟩))))))))))))))))))))))
                      · exact absurd (by rw [abs_of_neg sb1, abs_of_neg sb2] at ht; exact neg_inj.mp ht) hne
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨sa2, sb1, sb2, sa1⟩))))))))))))))))))))))
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sa2, sb1, sb2, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb2] at ht ⊢; first | exact ht | exact ht.symm))⟩))))))))))))))))))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sa2, sb1, sb2, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb2] at ht ⊢; first | exact ht | exact ht.symm))⟩)))))))))))))))))))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sa2, sb1, sb2, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb2] at ht ⊢; first | exact ht | exact ht.symm))⟩)))))))))))))))))
                  · rcases lt_or_gt_of_ne hb2 with sb2 | sb2
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sa1, sb2, sb1, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb1] at ht ⊢; first | exact ht | exact ht.symm))⟩)))))))))))))))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sa1, sb2, sb1, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb1] at ht ⊢; first | exact ht | exact ht.symm))⟩)))))))))))))))))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sa1, sb2, sb1, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb1] at ht ⊢; first | exact ht | exact ht.symm))⟩))))))))))))))))))
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sb1, sb2, sa1, sa2⟩))))))))))))))))
                      · exact absurd (by rwa [abs_of_pos sb1, abs_of_pos sb2] at ht) hne
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sb1, sb2, sa1, sa2⟩))))))))))))))))
                · rcases lt_or_gt_of_ne hb1 with sb1 | sb1
                  · rcases lt_or_gt_of_ne hb2 with sb2 | sb2
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sb2, sb1, sa2, (by first | exact ht | exact ht.symm)⟩))))))))))))))))))))
                      · exact absurd (by rw [abs_of_neg sb1, abs_of_neg sb2] at ht; exact neg_inj.mp ht) hne
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sb2, sb1, sa2, (by first | exact ht | exact ht.symm)⟩)))))))))))))))))))))
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sb1, sa2, sb2⟩)))))))))))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sb1, sa2, sb2⟩)))))))))))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sb1, sa2, sb2⟩)))))))))))
                  · rcases lt_or_gt_of_ne hb2 with sb2 | sb2
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sb2, sa2, sb1, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb1] at ht ⊢; first | exact ht | exact ht.symm))⟩))))))))))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sb2, sa2, sb1, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb1] at ht ⊢; first | exact ht | exact ht.symm))⟩))))))))))))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sb2, sa2, sb1, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb1] at ht ⊢; first | exact ht | exact ht.symm))⟩)))))))))))))
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sa2, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb1, abs_of_pos sb2] at ht ⊢; first | exact ht | exact ht.symm)), sb1⟩)))))))))
                      · exact absurd (by rwa [abs_of_pos sb1, abs_of_pos sb2] at ht) hne
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sa2, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb1, abs_of_pos sb2] at ht ⊢; first | exact ht | exact ht.symm)), sb2⟩))))))))
              · rcases lt_or_gt_of_ne ha2 with sa2 | sa2
                · rcases lt_or_gt_of_ne hb1 with sb1 | sb1
                  · rcases lt_or_gt_of_ne hb2 with sb2 | sb2
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sb1, sb2, sa1, (by first | exact ht | exact ht.symm)⟩)))))))))))))))))))))
                      · exact absurd (by rw [abs_of_neg sb1, abs_of_neg sb2] at ht; exact neg_inj.mp ht) hne
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sb1, sb2, sa1, (by first | exact ht | exact ht.symm)⟩))))))))))))))))))))
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sb1, sa1, sb2, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb2] at ht ⊢; first | exact ht | exact ht.symm))⟩)))))))))))))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sb1, sa1, sb2, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb2] at ht ⊢; first | exact ht | exact ht.symm))⟩))))))))))))))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sb1, sa1, sb2, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb2] at ht ⊢; first | exact ht | exact ht.symm))⟩))))))))))))
                  · rcases lt_or_gt_of_ne hb2 with sb2 | sb2
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sb2, sa1, sb1⟩)))))))))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sb2, sa1, sb1⟩)))))))))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sb2, sa1, sb1⟩)))))))))))
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sa1, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb1, abs_of_pos sb2] at ht ⊢; first | exact ht | exact ht.symm)), sb1⟩))))))))
                      · exact absurd (by rwa [abs_of_pos sb1, abs_of_pos sb2] at ht) hne
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa2, sa1, (by first | exact ht | exact ht.symm | (simp only [abs_of_pos sb1, abs_of_pos sb2] at ht ⊢; first | exact ht | exact ht.symm)), sb2⟩)))))))))
                · rcases lt_or_gt_of_ne hb1 with sb1 | sb1
                  · rcases lt_or_gt_of_ne hb2 with sb2 | sb2
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sb1, sb2, sa1, sa2⟩)))))))))))))))
                      · exact absurd (by rw [abs_of_neg sb1, abs_of_neg sb2] at ht; exact neg_inj.mp ht) hne
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sb1, sb2, sa1, sa2⟩)))))))))))))))
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sb1, sa1, sa2, sb2⟩))))))))))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sb1, sa1, sa2, sb2⟩))))))))))
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sb1, sa1, sa2, sb2⟩))))))))))
                  · rcases lt_or_gt_of_ne hb2 with sb2 | sb2
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sb2, sa2, sa1, sb1⟩))))))))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sb2, sa2, sa1, sb1⟩))))))))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sb2, sa2, sa1, sb1⟩))))))))))
                    · rcases lt_trichotomy |b₁| |b₂| with ht | ht | ht
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sa2, sb1, sb2⟩)))))))
                      · exact absurd (by rwa [abs_of_pos sb1, abs_of_pos sb2] at ht) hne
                      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sa1, sa2, sb1, sb2⟩)))))))
            intro a₁ b₁ a₂ b₂ c hf
            refine ⟨hDiag _ _ _ _ _ hf, hDiag _ _ _ _ _ ?_, hList _ _ _ _⟩
            obtain ⟨h1, h2, h3⟩ := hf
            exact ⟨h2, h1, fun k => by rw [h3 k]; ring⟩
          · intro a' A θ b' c' hf
            refine ⟨hC _ _ _ _ _ hf, ?_⟩
            intro ha
            have hc : ∀ k, h k = c' := fun k => by rw [hf.2.2.2.2 k, ha]; ring
            refine ⟨fun hr => ?_, fun hr => hT (fun k => by rw [hc k]; exact hr)⟩
            simpa using hL 0 (by rw [hc 0]; exact hr) (fun j hj => absurd hj (Nat.not_lt_zero _))
