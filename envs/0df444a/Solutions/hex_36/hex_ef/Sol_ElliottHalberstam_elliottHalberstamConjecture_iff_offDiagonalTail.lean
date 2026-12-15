-- Prove2me | solution 1 for ElliottHalberstam.elliottHalberstamConjecture_iff_offDiagonalTail
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:31:08.693926+00:00
-- url     : https://prove2.me/submissions/2a508f74-2e67-4714-bbf7-94fb1b5203b8

import Mathlib
import Definitions.hex_d4.hex_7c.Def_EH_CharacterOffDiagonal
import Theorems.hex_af.hex_95.Thm_ElliottHalberstam_ehLevelPsi_iff_ehLevelTheta
import Theorems.hex_2f.hex_c3.Thm_ElliottHalberstam_elliottHalberstamConjecture_iff_theta
import Theorems.hex_a6.hex_35.Thm_ElliottHalberstam_bombieriVinogradovPsi
import Theorems.hex_a4.hex_b4.Thm_ElliottHalberstam_ehLevelPsi_iff_primitiveCancellation
import Theorems.hex_a5.hex_ed.Thm_ElliottHalberstam_primitiveBound_iff_largeConductorBound
import Theorems.hex_9d.hex_be.Thm_ElliottHalberstam_largeConductorBound_iff_tail
import Theorems.hex_74.hex_d3.Thm_ElliottHalberstam_diagonalRoot_saving
import Theorems.hex_bb.hex_8b.Thm_ElliottHalberstam_offDiagonal_sandwich

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem EPsi_nonneg (x : ℝ) (q : ℕ) : 0 ≤ EPsi x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem sum_EPsi_mono {θ θ' : ℝ} (h : θ' ≤ θ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊x ^ θ'⌋₊, EPsi x q ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q :=
  sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.floor_le_floor (rpow_le_rpow_of_exponent_le hx h)))
    fun q _ _ ↦ EPsi_nonneg x q

theorem EHLevelPsi.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevelPsi θ) : EHLevelPsi θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  exact ⟨C, hC, fun x hx ↦ (sum_EPsi_mono h (by linarith)).trans (hb x hx)⟩

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The conjecture in the `ψ` form is equivalent to the conjecture in the `ϑ` form. -/
theorem elliottHalberstamConjecturePsi_iff_theta :
    ElliottHalberstamConjecturePsi ↔ ElliottHalberstamConjectureTheta :=
  forall₂_congr fun _ hθ ↦ ehLevelPsi_iff_ehLevelTheta hθ

end ElliottHalberstam
end

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- **The `π` form of the Elliott–Halberstam conjecture is equivalent to the `ψ` form.** -/
theorem elliottHalberstamConjecture_iff_psi :
    ElliottHalberstamConjecture ↔ ElliottHalberstamConjecturePsi :=
  elliottHalberstamConjecture_iff_theta.trans elliottHalberstamConjecturePsi_iff_theta.symm

end ElliottHalberstam
end

section
open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

theorem diagonalRoot_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ diagonalRoot x D q :=
  div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

end ElliottHalberstam
end

section
open Finset
open scoped Classical

namespace ElliottHalberstam

theorem largeConductorTail_iff_offDiagonalTail {σ θ A : ℝ} (hθ : θ < 1) (hA : 0 < A) :
    LargeConductorTail σ θ A (A + A + 7) ↔ OffDiagonalTail σ θ A := by
  constructor
  · rintro ⟨C, hC, hc⟩
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    refine le_trans (sum_le_sum ?_) (hc x hx)
    intro q hq
    have := (mem_Ioc.mp hq).1
    have : NeZero q := ⟨by omega⟩
    exact (offDiagonal_sandwich x _).1
  · rintro ⟨C, hC, hc⟩
    obtain ⟨K, hK, hk⟩ := diagonalRoot_saving hθ hA
    refine ⟨C + K, by positivity, fun x hx ↦ ?_⟩
    let D := ⌊Real.log x ^ (A + A + 7)⌋₊
    let S := Ioc ⌊x ^ σ⌋₊ ⌊x ^ θ⌋₊
    have hd : ∑ q ∈ S, diagonalRoot x D q ≤ K * x / Real.log x ^ A := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
        (fun q _ _ ↦ diagonalRoot_nonneg x D q)) (hk x hx)
      intro q hq
      simp only [S, mem_Ioc, mem_Icc] at hq ⊢
      omega
    calc
      _ ≤ ∑ q ∈ S, (EOff x D q + diagonalRoot x D q) := by
        refine sum_le_sum fun q hq ↦ ?_
        have := (mem_Ioc.mp hq).1
        have : NeZero q := ⟨by omega⟩
        exact (offDiagonal_sandwich x D).2
      _ ≤ _ := by
        rw [sum_add_distrib, add_mul, add_div]
        exact add_le_add (hc x hx) hd

/-- The ψ level is equivalent to the off-diagonal target at every saving exponent. -/
theorem ehLevelPsi_iff_offDiagonalTail {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ < 1) :
    EHLevelPsi θ ↔ ∀ A : ℝ, 0 < A → OffDiagonalTail σ θ A := by
  rw [ehLevelPsi_iff_primitiveCancellation hθ]
  have he (A : ℝ) (hA : 0 < A) :=
    ((primitiveBound_iff_largeConductorBound hθ hA (by linarith : 0 ≤ A + A + 7)).trans
      (largeConductorBound_iff_tail hσ hA (by linarith : 0 ≤ A + A + 7))).trans
      (largeConductorTail_iff_offDiagonalTail hθ hA)
  exact ⟨fun h A hA ↦ (he A hA).mp (h A hA), fun h A hA ↦ (he A hA).mpr (h A hA)⟩

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {σ : ℝ} (hσ : σ < 1 / 2) :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A → OffDiagonalTail σ θ A := by
  rw [elliottHalberstamConjecture_iff_psi]
  constructor
  · exact fun h θ _ ht ↦ (ehLevelPsi_iff_offDiagonalTail hσ ht).mp (h θ ht)
  · intro h θ hθ
    by_cases hhalf : θ < 1 / 2
    · exact bombieriVinogradovPsi θ hhalf
    let t := (θ + 1) / 2
    have ht : t < 1 := by unfold t; linarith
    have ht' : 1 / 2 < t := by unfold t; linarith
    exact EHLevelPsi.mono (by unfold t; linarith : θ ≤ t)
      ((ehLevelPsi_iff_offDiagonalTail hσ ht).mpr (h t ht' ht))
