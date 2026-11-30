-- Prove2me | solution 1 for GlobalTheory.BadShare.mass_samePart_one_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:59.625925+00:00
-- url     : https://prove2.me/submissions/0e5b2627-4c61-4d8b-8b74-f34fcaa03896

import Mathlib
import Definitions.hex_d2.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SamePartIffOfNeZero
import Definitions.hex_90.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassDivisorBoundStatement
import Definitions.hex_47.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassUnionBoundsStatement
import Definitions.hex_35.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardIrreducibleSamePrimeToPartRootsLeStatement
import Definitions.hex_26.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassSamePartOneFactorLe
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_BadShare_dvd_of_samePart_roots
import Theorems.hex_31.hex_2e.Thm_GlobalTheory_BadShare_card_primeFactors_pow_sub_one_le
import Theorems.hex_f2.hex_40.Thm_GlobalTheory_BadShare_sum_mul_pow_le
import Theorems.hex_43.hex_e7.Thm_GlobalTheory_BadShare_mem_sqSet
import Theorems.hex_22.hex_ed.Thm_GlobalTheory_T_card_irreducible_samePrimeToPart_roots_le
import Theorems.hex_e1.hex_87.Thm_GlobalTheory_T_squarefreeLabelTorusMass_divisor_bound
import Theorems.hex_77.hex_cf.Thm_GlobalTheory_T_squarefreeLabelTorusMass_union_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare
namespace GlobalTheory.BadShare
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime], ∀ N : ℕ, 2 ^ 12 ≤ g → (mass g N fun f => ∃ l : ℕ, l.Prime ∧ ¬ BB g N l ∧ ∃ P : (ZMod g)[X], P.Monic ∧ Irreducible P ∧ P ∣ f ∧ ∃ x ∈ P.aroots (AlgebraicClosure (ZMod g)), ∃ y ∈ P.aroots (AlgebraicClosure (ZMod g)), x ≠ y ∧ SamePart l x y) ≤ 12 * Real.logb 2 g / Real.sqrt g := by
  intro g _ N hg
  have hg2 : 2 ≤ g := le_trans (by norm_num) hg
  obtain ⟨-, -, hunion, -⟩ := GlobalTheory.T.squarefreeLabelTorusMass_union_bounds g N
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → Finset (ZMod g)[X], S = fun d l => (sqSet g d).filter fun P =>
      Irreducible P ∧ ∃ x ∈ P.aroots (AlgebraicClosure (ZMod g)),
        ∃ y ∈ P.aroots (AlgebraicClosure (ZMod g)), x ≠ y ∧ SamePart l x y := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → Finset ℕ,
      L = fun d => (g ^ d - 1).primeFactors.filter fun l => ¬ BB g N l := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (g : ℝ) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hr0 : 0 < r := hr ▸ Real.rpow_pos_of_pos hgpos _
  have hr4 : r ^ 4 = g := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hgpos.le]
    norm_num
  have hr8 : 8 ≤ r := by
    by_contra h
    have h1 : r ^ 4 < 8 ^ 4 := pow_lt_pow_left₀ (lt_of_not_ge h) hr0.le (by norm_num)
    have h2' : 4096 ≤ g := by simpa using hg
    have h2 : (4096 : ℝ) ≤ (g : ℝ) := by exact_mod_cast h2'
    norm_num at h1
    linarith
  have hlog : 0 ≤ Real.logb 2 g :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ g))
  have hstep3 : ∀ d ∈ Finset.Icc 2 N, ∀ l ∈ L d, mass g N (fun f => ∃ P ∈ S d l, P ∣ f) ≤
      (g : ℝ) ^ ((3 * d : ℝ) / 4) * (((g ^ d - 1 : ℕ) : ℝ))⁻¹ := by
    intro d hd l hl
    rw [Finset.mem_Icc] at hd
    simp only [hL, Finset.mem_filter, Nat.mem_primeFactors] at hl
    calc mass g N (fun f => ∃ P ∈ S d l, P ∣ f)
        ≤ ∑ P ∈ S d l, mass g N (fun f => P ∣ f) :=
          hunion _ (S d l) _ (fun P f => P ∣ f) (fun f _ hf => hf)
      _ ≤ ∑ P ∈ S d l, (((g ^ d - 1 : ℕ) : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro P hP
          simp only [hS, Finset.mem_filter] at hP
          have h1 := (GlobalTheory.T.squarefreeLabelTorusMass_divisor_bound g).2 N d P hP.1
          rw [torusCard_irreducible hP.2.1, (mem_sqSet.mp hP.1).2.1] at h1
          exact h1
      _ = ((S d l).card : ℝ) * (((g ^ d - 1 : ℕ) : ℝ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (g : ℝ) ^ ((3 * d : ℝ) / 4) * (((g ^ d - 1 : ℕ) : ℝ))⁻¹ := by
          gcongr
          have := GlobalTheory.T.card_irreducible_samePrimeToPart_roots_le g N d l hd.1 hd.2 hl.1.1 hl.2
          rw [hS]
          exact this
  have hstep2 : ∀ d ∈ Finset.Icc 2 N, mass g N (fun f => ∃ l ∈ L d, ∃ P ∈ S d l, P ∣ f) ≤
      ((d : ℝ) * Real.logb 2 g) * ((g : ℝ) ^ ((3 * d : ℝ) / 4) * (((g ^ d - 1 : ℕ) : ℝ))⁻¹) := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    calc mass g N (fun f => ∃ l ∈ L d, ∃ P ∈ S d l, P ∣ f)
        ≤ ∑ l ∈ L d, mass g N (fun f => ∃ P ∈ S d l, P ∣ f) :=
          hunion _ (L d) _ (fun l f => ∃ P ∈ S d l, P ∣ f) (fun f _ hf => hf)
      _ ≤ ∑ l ∈ L d, (g : ℝ) ^ ((3 * d : ℝ) / 4) * (((g ^ d - 1 : ℕ) : ℝ))⁻¹ :=
          Finset.sum_le_sum (hstep3 d hd)
      _ = ((L d).card : ℝ) * ((g : ℝ) ^ ((3 * d : ℝ) / 4) * (((g ^ d - 1 : ℕ) : ℝ))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) * Real.logb 2 g) * ((g : ℝ) ^ ((3 * d : ℝ) / 4) * (((g ^ d - 1 : ℕ) : ℝ))⁻¹) := by
          gcongr
          calc ((L d).card : ℝ) ≤ ((g ^ d - 1).primeFactors.card : ℝ) := by
                exact_mod_cast Finset.card_le_card (by rw [hL]; exact Finset.filter_subset _ _)
            _ ≤ d * Real.logb 2 g := card_primeFactors_pow_sub_one_le hg2 (by omega)
  have hstep1 : (mass g N fun f => ∃ l : ℕ, l.Prime ∧ ¬ BB g N l ∧ ∃ P : (ZMod g)[X], P.Monic ∧
      Irreducible P ∧ P ∣ f ∧ ∃ x ∈ P.aroots (AlgebraicClosure (ZMod g)),
        ∃ y ∈ P.aroots (AlgebraicClosure (ZMod g)), x ≠ y ∧ SamePart l x y) ≤
      ∑ d ∈ Finset.Icc 2 N, mass g N (fun f => ∃ l ∈ L d, ∃ P ∈ S d l, P ∣ f) := by
    apply hunion
    rintro f hf ⟨l, hl, hBB, P, hPm, hPi, hPf, x, hx, y, hy, hxy, hs⟩
    have hfm := mem_sqSet.mp hf
    have hP0 : P.coeff 0 ≠ 0 := by
      intro h0
      exact hfm.2.2.2 (Polynomial.X_dvd_iff.mp (dvd_trans (Polynomial.X_dvd_iff.mpr h0) hPf))
    obtain ⟨hd2, hldvd⟩ := dvd_of_samePart_roots hPi hP0 hl hx hy hxy hs
    have hdN : P.natDegree ≤ N := hfm.2.1 ▸ Polynomial.natDegree_le_of_dvd hPf hfm.1.ne_zero
    refine ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hd2, hdN⟩, l, ?_, P, ?_, hPf⟩
    · simp only [hL, Finset.mem_filter, Nat.mem_primeFactors]
      refine ⟨⟨hl, hldvd, ?_⟩, hBB⟩
      have : 2 ≤ g ^ P.natDegree := le_trans hg2 (Nat.le_self_pow (by omega) g)
      omega
    · simp only [hS, Finset.mem_filter]
      exact ⟨mem_sqSet.mpr ⟨hPm, rfl, hPi.squarefree, hP0⟩, hPi, x, hx, y, hy, hxy, hs⟩
  have hE : ∀ d ∈ Finset.Icc 2 N,
      (g : ℝ) ^ ((3 * d : ℝ) / 4) * (((g ^ d - 1 : ℕ) : ℝ))⁻¹ ≤ 2 * r⁻¹ ^ d := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    have h1 : (g : ℝ) ^ ((3 * d : ℝ) / 4) = (r ^ d) ^ 3 := by
      rw [hr, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hgpos.le]
      congr 1
      push_cast
      ring
    have h2 : (((g ^ d - 1 : ℕ) : ℝ)) = (r ^ d) ^ 4 - 1 := by
      have : 1 ≤ g ^ d := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub this, Nat.cast_pow, Nat.cast_one, ← hr4, ← pow_mul, ← pow_mul, mul_comm]
    have hR : 8 ≤ r ^ d := le_trans hr8 (le_self_pow₀ (by linarith) (by omega))
    rw [h1, h2, inv_pow]
    generalize r ^ d = R at hR ⊢
    have h4 : (8 : ℝ) ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (by norm_num) hR 4
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  calc _ ≤ ∑ d ∈ Finset.Icc 2 N, mass g N (fun f => ∃ l ∈ L d, ∃ P ∈ S d l, P ∣ f) := hstep1
    _ ≤ ∑ d ∈ Finset.Icc 2 N, ((d : ℝ) * Real.logb 2 g) *
          ((g : ℝ) ^ ((3 * d : ℝ) / 4) * (((g ^ d - 1 : ℕ) : ℝ))⁻¹) := Finset.sum_le_sum hstep2
    _ ≤ ∑ d ∈ Finset.Icc 2 N, 2 * Real.logb 2 g * ((d : ℝ) * r⁻¹ ^ d) := by
        apply Finset.sum_le_sum
        intro d hd
        calc ((d : ℝ) * Real.logb 2 g) * ((g : ℝ) ^ ((3 * d : ℝ) / 4) * (((g ^ d - 1 : ℕ) : ℝ))⁻¹)
            ≤ ((d : ℝ) * Real.logb 2 g) * (2 * r⁻¹ ^ d) :=
              mul_le_mul_of_nonneg_left (hE d hd) (mul_nonneg (Nat.cast_nonneg _) hlog)
          _ = 2 * Real.logb 2 g * ((d : ℝ) * r⁻¹ ^ d) := by ring
    _ = 2 * Real.logb 2 g * ∑ d ∈ Finset.Icc 2 N, (d : ℝ) * r⁻¹ ^ d := by rw [Finset.mul_sum]
    _ ≤ 2 * Real.logb 2 g * (6 * r⁻¹ ^ 2) := by
        gcongr
        refine sum_mul_pow_le (inv_nonneg.mpr hr0.le) ?_ N
        rw [one_div]
        exact inv_anti₀ (by norm_num) hr8
    _ = 12 * Real.logb 2 g / Real.sqrt g := by
        have hsq : Real.sqrt g = r ^ 2 := by
          rw [← hr4, show r ^ 4 = (r ^ 2) ^ 2 by ring]
          exact Real.sqrt_sq (by positivity)
        rw [hsq]
        field_simp
        ring
end GlobalTheory.BadShare
