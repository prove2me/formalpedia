-- Prove2me | Definitions.hex_28.hex_8d.Def_RNotes_P2M_PartI_entry_13_6_1_y1_r3
-- name    : RNotes_P2M_PartI_entry_13_6_1_y1_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T02:56:03.028148+00:00
-- url     : https://prove2.me/theorems/288d9eed-a76b-5b69-a036-ce31f9547f8a
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_13_6_1_y1
-- statement:
--   Support module `RNotes.P2M.PartI.entry_13_6_1_y1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_13_6_1_y1 of the rnote repository at 4d5ddaa8.

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_06.hex_ce.Def_RNotes_Foundation_JacobiWeightedCubeBilateral
import Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_13_6_1_y1`

Title: Explicit recursive coefficient y1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.6.1, p. 285, eq. (13.1.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators

-- In weights zero and one the partition multiplicity tuple is unique.
private theorem c1361y1_part0 :
    ch13Partitions 0 = {fun _ : Fin 0 => (0 : Fin 1)} := by
  classical
  ext t
  constructor
  · intro ht
    apply Finset.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  · intro _
    rw [ch13Partitions]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact Fin.sum_univ_zero _

private theorem c1361y1_part1 :
    ch13Partitions 1 = {fun _ : Fin 1 => (1 : Fin 2)} := by
  classical
  ext t
  constructor
  · intro ht
    rw [ch13Partitions] at ht
    have hv : (t 0).val = 1 := by
      simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul] using
        (Finset.mem_filter.mp ht).2
    apply Finset.mem_singleton.mpr
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Fin.ext
    simpa using hv
  · intro ht
    rw [Finset.mem_singleton] at ht
    subst t
    norm_num [ch13Partitions, Fin.sum_univ_one]

-- The j=1 summand is zero because the preceding coefficient vector is zero.
private theorem c1361y1_rec (z : ℂ) :
    ch13Rec z (fun _ => 0) 1 = -(ch13ThetaScaled 2 0 1 z) / (1-z) := by
  classical
  norm_num [ch13Rec, Finset.sum_range_succ, c1361y1_part0, c1361y1_part1,
    Fin.sum_univ_zero, Fin.sum_univ_one, Fin.prod_univ_zero, Fin.prod_univ_one,
    qPoch, Finset.prod_range_succ, Nat.factorial] <;> ring

private theorem c1361y1_psi (z : ℂ) :
    thetaPsi z = RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
  unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
  apply tsum_congr
  intro n
  have ht := RNotesQseries.two_mul_triangular n
  have he : n * (n+1) / 2 = RNotesQseries.triangular n := by omega
  rw [he]

-- The integer exponent in theta_(1,1) is twice the forward triangular
-- exponent, even on the negative half-line.
theorem c1361y1_weighted (z : ℂ) (hz2 : ‖z^2‖ < 1) :
    ch13ThetaScaled 1 1 0 z = RNotes.eulerFunction (z^2)^3 := by
  rw [RNotes.JacobiWeightedCube.eulerFunction_cube_bilateral (z^2) hz2]
  unfold ch13ThetaScaled
  apply tsum_congr
  intro n
  have ht : (2 : ℤ) * (RNotes.thetaForwardExponent n : ℤ) = n * (n+1) := by
    rw [RNotes.thetaForwardExponent_cast, RNotes.thetaForwardInteger, mul_comm]
    exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)
  have he : (n*n+1*n+(0:ℤ)).toNat = 2 * RNotes.thetaForwardExponent n := by
    have he' : n*n+1*n+(0:ℤ) = ((2 * RNotes.thetaForwardExponent n : ℕ) : ℤ) := by
      push_cast
      nlinarith only [ht]
    exact (congrArg Int.toNat he').trans (Int.toNat_natCast _)
  have hf : ch13Falling n 1 = (n:ℂ) := by
    simp [ch13Falling]
  change (-1:ℂ)^n * ch13Falling n 1 * z^(n*n+1*n+(0:ℤ)).toNat =
    RNotes.JacobiWeightedCube.weightedTerm (z^2) n
  rw [hf, he, pow_mul, RNotes.JacobiWeightedCube.weightedTerm, Int.cast_negOnePow]

-- The regularizing exponent makes the numerator exactly the negative
-- of f(-z,-z), by the bijective integer shift n ↦ n+1.
private theorem c1361y1_numerator (z : ℂ) (hz0 : z ≠ 0) :
    ch13ThetaScaled 2 0 1 z = -RNotes.ramanujanTheta (-z) (-z) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => n+1
      invFun := fun n => n-1
      left_inv := by
        intro n
        change (n + 1) - 1 = n
        omega
      right_inv := by
        intro n
        change (n - 1) + 1 = n
        omega }
  have hr : z^2 = (-z)*(-z) := by ring
  have hd : -z/z = (-1:ℂ) := by field_simp [hz0]
  unfold ch13ThetaScaled RNotes.ramanujanTheta
  calc
    _ = ∑' n : ℤ, -RNotes.ramanujanThetaTerm (-z) (-z) (e n) := by
      apply tsum_congr
      intro n
      have hterm := RNotes.thetaTerm_eq_jacobiTerm_of_sq
        (-z) (-z) z (neg_ne_zero.mpr hz0) (neg_ne_zero.mpr hz0) hr (e n)
      rw [hd] at hterm
      rw [hterm]
      change (-1:ℂ)^n * ch13Falling n 0 * z^(n*n+2*n+(1:ℤ)).toNat =
        -((-1:ℂ)^(n+1) * z^((n+1)^2 : ℤ))
      have he : (n*n+2*n+(1:ℤ)).toNat = ((n+1)^2 : ℤ).toNat := by
        congr 1
        ring
      have hp : z^((n+1)^2 : ℤ).toNat = z^((n+1)^2 : ℤ) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (sq_nonneg (n+1))]
      rw [show ch13Falling n 0 = 1 by simp [ch13Falling], mul_one, he, hp,
        zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0) n 1, zpow_one]
      ring
    _ = _ := by
      rw [tsum_neg, e.tsum_eq]

private theorem c1361y1_main (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    thetaPsi z ≠ 0 ∧
    ch13Y z 1 = 1 / ((1-z) * thetaPsi z^2) := by
  have hz2 : ‖z^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  let E : ℂ := RNotes.qPochhammerInfinity (z^2) (z^2)
  let O : ℂ := RNotes.qPochhammerInfinity z (z^2)
  have hE : E ≠ 0 := RNotes.eulerPochhammerInfinity_ne_zero (z^2) hz2
  have hO : O ≠ 0 := RNotes.PartII.Chapter04.Entry_4_2_7.oddProduct_ne_zero z hz
  have h1 : 1-z ≠ 0 := by
    intro h
    have h' : z = 1 := (sub_eq_zero.mp h).symm
    rw [h', norm_one] at hz
    exact (lt_irrefl (1:ℝ)) hz
  have hpsi : thetaPsi z = E/O := by
    rw [c1361y1_psi]
    exact (RNotes.PartII.Chapter04.Entry_4_2_7.specializedProductQuotient_eq_psi z hz).symm
  have htheta : RNotes.ramanujanTheta (-z) (-z) = O*O*E := by
    have hm : (-z)*(-z) = z^2 := by ring
    have hb : ‖(-z)*(-z)‖ < 1 := by rwa [hm]
    rw [RNotes.ramanujanTheta_eq_thetaProduct (-z) (-z)
      (neg_ne_zero.mpr hz0) (neg_ne_zero.mpr hz0) hb]
    unfold RNotes.ramanujanThetaProduct
    rw [neg_neg, hm]
  constructor
  · rw [hpsi]
    exact div_ne_zero hE hO
  · have hy : ch13Y z 1 =
        ch13Rec z (fun _ => 0) 1 / ch13ThetaScaled 1 1 0 z := by
      simp [ch13Y, ch13YVec]
    rw [hy, c1361y1_rec, c1361y1_numerator z hz0, htheta,
      c1361y1_weighted z hz2, neg_neg, hpsi]
    change ((O*O*E)/(1-z))/E^3 = 1/((1-z)*(E/O)^2)
    field_simp [hE, hO, h1] <;> ring

theorem entry_13_6_1_y1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    thetaPsi (q : ℂ) ≠ 0 ∧
    ch13Y (q : ℂ) 1 = 1 / ((1 - (q : ℂ)) * thetaPsi (q : ℂ) ^ 2) := by
  have hqC0 : (q : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hq0)
  have hqC : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    linarith
  exact c1361y1_main (q : ℂ) hqC0 hqC
end RamanujanLostNotebook.PartI


