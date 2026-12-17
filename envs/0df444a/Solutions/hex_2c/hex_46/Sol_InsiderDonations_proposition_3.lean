-- Prove2me | solution 1 for InsiderDonations.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T17:20:11.319916+00:00
-- url     : https://prove2.me/submissions/3b87b02a-7b81-4bd8-b26f-cfb4aea074bc

import Mathlib
import Definitions.hex_2f.hex_33.Def_InsiderDonations_Model
import Theorems.hex_ec.hex_35.Thm_InsiderDonations_proposition_1
import Theorems.hex_08.hex_b4.Thm_InsiderDonations_eta_mse
import Theorems.hex_7c.hex_5b.Thm_InsiderDonations_eq_A6

open MeasureTheory ProbabilityTheory
open InsiderDonations

theorem solution {m n : ℕ} (P : Params m n) (hP : P.Standing) (hτo : 0 < P.τo) :
    ((∃ s, IsLinEq P s) ∧ ∀ s, IsLinEq P s → priceEff P s = OmegaF m n P.τo P.τc P.σv) ∧
    (deriv (fun x : ℝ => OmegaF x n P.τo P.τc P.σv) m >
        deriv (fun x : ℝ => OmegaF m x P.τo P.τc P.σv) n ∧
      deriv (fun x : ℝ => OmegaF m x P.τo P.τc P.σv) n > 0) ∧
    (deriv (fun t => OmegaF m n t P.τc P.σv) P.τo < 0 ∧
      deriv (fun t => OmegaF m n P.τo t P.σv) P.τc < 0) := by
  rcases hP with ⟨hm1, hvbar, hH, hI, hσv, hσu, hσψ, hω, hω1, hτc_le, hτo_lt, hint⟩
  have hP' : P.Standing := ⟨hm1, hvbar, hH, hI, hσv, hσu, hσψ, hω, hω1, hτc_le, hτo_lt, hint⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN : 0 < P.N := by unfold Params.N; positivity
  have h1mτc : 0 < 1 - P.τc := by linarith
  have hB : 0 < P.B := by
    unfold Params.B
    have : 0 ≤ (n : ℝ) * P.τo := by positivity
    nlinarith
  have hmN2 : 0 < (m : ℝ) * P.N ^ 2 := by positivity
  have hrad_div : 0 < 4 * P.σv ^ 2 * P.A * P.B / (m * P.N ^ 2) :=
    lt_of_le_of_lt (sq_nonneg P.σψ) hint
  have h4AB : 0 < 4 * P.σv ^ 2 * P.A * P.B := by
    have := mul_pos hrad_div hmN2
    rwa [div_mul_cancel₀ _ hmN2.ne'] at this
  have hA : 0 < P.A := by
    by_contra hA_le
    push Not at hA_le
    have h1 : 4 * P.σv ^ 2 * P.A * P.B ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hA_le) hB.le
    linarith
  have hrad : 0 < 4 * P.σv ^ 2 * P.A * P.B - m * P.N ^ 2 * P.σψ ^ 2 := by
    have hlt := (lt_div_iff₀ hmN2).mp hint
    linarith
  have hlamStar : 0 < lamStar P := by
    unfold lamStar
    exact div_pos (Real.sqrt_pos.mpr hrad) (by positivity)
  have hN_ne : P.N ≠ 0 := hN.ne'
  have hA_ne : P.A ≠ 0 := hA.ne'
  have hω_ne : P.omega ≠ 0 := hω.ne'
  have hτo_ne : P.τo ≠ 0 := hτo.ne'
  have hσv_ne : P.σv ≠ 0 := hσv.ne'
  have hlamStar_ne : lamStar P ≠ 0 := hlamStar.ne'
  -- Part (a): existence and closed form of price efficiency
  have hEq_exists : IsLinEq P (eqProfile P) := by
    refine (proposition_1 P hP' hτo (eqProfile P)).2 ⟨?_, ?_, rfl, rfl⟩
    · intro j v
      simp only [trade, eqProfile, Params.N] at hN_ne ⊢
      field_simp [hN_ne, hlamStar_ne, hτo_ne]
      ring
    · intro i v ψ
      simp only [donate, eqProfile, Params.N] at hN_ne ⊢
      field_simp [hN_ne, hlamStar_ne, hω_ne, hτo_ne]
      ring
  have hPriceEff_eqProfile : priceEff P (eqProfile P) = OmegaF m n P.τo P.τc P.σv := by
    have hmse := eta_mse P hP' hτo
    have hint_eq : ∫ ω, (price (eqProfile P) (orderFlow P (eqProfile P) ω) - ω.1) ^ 2 ∂(law P) =
        (1 - eta P) * P.σv ^ 2 := by
      have h1 : (∫ ω, (price (eqProfile P) (orderFlow P (eqProfile P) ω) - ω.1) ^ 2 ∂(law P)) /
          P.σv ^ 2 = 1 - eta P := by linarith
      exact (div_eq_iff (pow_ne_zero 2 hσv_ne)).mp h1
    unfold priceEff OmegaF
    rw [hint_eq]
    unfold eta Params.B Params.N
    unfold Params.A at hA_ne
    have h1 : 1 - ((m : ℝ) * (1 - P.τc) + (n : ℝ) * P.τo) / ((1 + m + n) * P.τo) =
        ((1 + m) * P.τo - m * (1 - P.τc)) / ((1 + m + n) * P.τo) := by
      field_simp [hN_ne, hτo_ne]
      ring
    rw [h1]
    field_simp [hN_ne, hτo_ne, hA_ne, hσv_ne]
  have hPartA : (∃ s, IsLinEq P s) ∧ ∀ s, IsLinEq P s → priceEff P s = OmegaF m n P.τo P.τc P.σv := by
    refine ⟨⟨eqProfile P, hEq_exists⟩, fun s hs => ?_⟩
    have ⟨ht, hd, hα, hlam⟩ := (proposition_1 P hP' hτo s).1 hs
    have hprice_eq : ∀ ω : Outcome m,
        price s (orderFlow P s ω) = price (eqProfile P) (orderFlow P (eqProfile P) ω) := by
      intro ω
      have htrade_eq : ∀ j v, trade s j v = trade (eqProfile P) j v := by
        intro j v
        rw [ht j v]
        simp only [trade, eqProfile, Params.N] at hN_ne ⊢
        field_simp [hN_ne, hlamStar_ne, hτo_ne]
        ring
      have hdonate_eq : ∀ i v ψ, donate s i v ψ = donate (eqProfile P) i v ψ := by
        intro i v ψ
        rw [hd i v ψ]
        simp only [donate, eqProfile, Params.N] at hN_ne ⊢
        field_simp [hN_ne, hlamStar_ne, hω_ne, hτo_ne]
        ring
      have hy_eq : orderFlow P s ω = orderFlow P (eqProfile P) ω := by
        unfold orderFlow
        simp only [htrade_eq, hdonate_eq]
      unfold price
      rw [hy_eq, hα, hlam]
      rfl
    have heff : priceEff P s = priceEff P (eqProfile P) := by
      unfold priceEff
      simp_rw [hprice_eq]
    rw [heff, hPriceEff_eqProfile]
  -- Parts (b) and (c): signs of derivatives from `(A6)`
  have hA_eq : (1 + (m : ℝ)) * P.τo - (m : ℝ) * (1 - P.τc) = P.A := rfl
  have ⟨hdm, hdn, hdτo, hdτc, hdiff, hsigns⟩ :=
    eq_A6 (m : ℝ) (n : ℝ) P.τo P.τc P.σv hσv (by rwa [hA_eq])
  have ⟨_, hdn_pos, hdτo_neg, hdτc_neg, hdiff_pos⟩ :=
    hsigns hm hn hτo hτc_le hτo_lt (by rwa [hA_eq])
  have hpartB :
      deriv (fun x : ℝ => OmegaF x n P.τo P.τc P.σv) m >
        deriv (fun x : ℝ => OmegaF m x P.τo P.τc P.σv) n ∧
      deriv (fun x : ℝ => OmegaF m x P.τo P.τc P.σv) n > 0 := by
    constructor
    · linarith
    · rw [hdn.deriv]; exact hdn_pos
  have hpartC :
      deriv (fun t => OmegaF m n t P.τc P.σv) P.τo < 0 ∧
      deriv (fun t => OmegaF m n P.τo t P.σv) P.τc < 0 := by
    exact ⟨by rw [hdτo.deriv]; exact hdτo_neg, by rw [hdτc.deriv]; exact hdτc_neg⟩
  exact ⟨hPartA, hpartB, hpartC⟩
