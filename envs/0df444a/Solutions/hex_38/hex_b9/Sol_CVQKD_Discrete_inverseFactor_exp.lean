-- Prove2me | solution 1 for CVQKD.Discrete.inverseFactor_exp
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:56.53057+00:00
-- url     : https://prove2.me/submissions/4f76f126-ef97-4b8f-9bb1-a5dc36c03e50

import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression

noncomputable section

section
/-! Identification of the explicit finite factor with the matrix exponential
of the truncated creation matrix, in the order used in the score bound. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

private theorem creationMatrix_pow {m : ℕ} (i j : Fin m) (n : ℕ) :
    (creationMatrix m ^ n) i j =
      if i.val = j.val + n then (rootFac i.val : ℂ) / rootFac j.val else 0 := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero, Fin.val_inj]
    by_cases h : i = j
    · subst i
      rw [if_pos rfl, if_pos rfl, div_self (rootFac_ne j.val)]
    · rw [if_neg h, if_neg h]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hij : i.val = j.val + (n + 1)
    · let k : Fin m := ⟨j.val + 1, by omega⟩
      have hk : k.val = j.val + 1 := rfl
      rw [if_pos hij, Finset.sum_eq_single k]
      · rw [ih k, if_pos (by omega)]
        change _ * (if k.val = j.val + 1 then (Real.sqrt (j.val + 1 : ℝ) : ℂ) else 0) = _
        rw [if_pos hk, hk, rootFac_succ, Complex.ofReal_mul]
        have hr : (Real.sqrt (j.val + 1 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [rootFac_ne j.val]
      · intro l _ hl
        have hn : l.val ≠ j.val + 1 := by omega
        simp [creationMatrix, hn]
      · simp
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k _
      rw [ih k]
      by_cases hk : k.val = j.val + 1
      · rw [if_neg (by omega), zero_mul]
      · simp [creationMatrix, hk]

private theorem creationMatrix_pow_zero (m n : ℕ) (hn : m ≤ n) : creationMatrix m ^ n = 0 := by
  apply Matrix.ext
  intro i j
  rw [creationMatrix_pow, if_neg (by omega), Matrix.zero_apply]

private theorem creationMatrix_exp {m : ℕ} (t : ℂ) (i j : Fin m) :
    NormedSpace.exp (t • creationMatrix m) i j = raiseCoeff t i.val j.val := by
  have he : NormedSpace.exp (t • creationMatrix m) =
      ∑ n ∈ Finset.range m, (n.factorial : ℂ)⁻¹ • (t • creationMatrix m) ^ n := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    apply tsum_eq_sum
    intro n hn
    rw [smul_pow, creationMatrix_pow_zero m n (by simpa using hn), smul_zero, smul_zero]
  rw [he, Matrix.sum_apply, raiseCoeff]
  simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, creationMatrix_pow]
  by_cases hij : j.val ≤ i.val
  · rw [if_pos hij, Finset.sum_eq_single (i.val - j.val)]
    · rw [if_pos (by omega)]
      ring
    · intro k _ h
      rw [if_neg (by omega), mul_zero, mul_zero]
    · intro h
      simp only [Finset.mem_range] at h
      omega
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (by omega), mul_zero, mul_zero]
end CVQKD.Discrete
end

/-! Identification of the explicit finite factor with the matrix exponential
of the truncated creation matrix, in the order used in the score bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution (m : ℕ) (d : ℝ) (w : ℂ) :
    inverseFactor m d w = levelMatrix
      (NormedSpace.exp ((-w) • creationMatrix m) *
        Matrix.diagonal (fun j : Fin m => (Real.sqrt d : ℂ) ^ (j.val + 1))) := by
  unfold inverseFactor
  congr 1
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, creationMatrix_exp]
  rfl
