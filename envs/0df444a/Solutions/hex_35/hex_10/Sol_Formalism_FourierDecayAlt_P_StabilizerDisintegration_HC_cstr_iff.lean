-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.cstr_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:31:00.719979+00:00
-- url     : https://prove2.me/submissions/5d970a32-c1a7-447b-8c24-59a21c166a45

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux2
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (c : Fin (2 * 0 + k + 1) → Fin r → ℂ) :
    Cstr z c ↔ c = extC z (fun i a => c i.castSucc a)  := by
  have hne : hb z (Fin.last (2 * 0 + k)) ≠ 0 := by
    classical
    obtain ⟨hz1, hz2⟩ := hz
    have hev : (U.eB k r 0 (Sum.inl (Sum.inr (Fin.last (2 * 0 + k))))).val = r + k := by
      simp only [U.eB, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.coe_castAdd, Fin.coe_natAdd, Fin.val_last]
      omega
    have hHk : hb z (Fin.last (2 * 0 + k)) = - z (U.eB k r 0 (Sum.inl (Sum.inr (Fin.last (2 * 0 + k))))) := by
      simp only [hb, yb, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (Fin.last (2 * 0 + k))]
      · simp [Hpk]
      · intro j _ hj
        have : Hpk k 0 (Fin.last (2 * 0 + k)) j = 0 := by
          unfold Hpk
          split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; rename_i h; exact hj h.2.2.symm) | (exfalso; rename_i h; exact hj h.symm)
        simp [this]
      · simp
    intro h0
    rw [hHk, neg_eq_zero] at h0
    have hz0 : ∀ i : Fin (2 * r + k + 1), i.val = r + k → z i = 0 := by
      intro i hi
      have : i = U.eB k r 0 (Sum.inl (Sum.inr (Fin.last (2 * 0 + k)))) := Fin.ext (by rw [hev]; exact hi)
      rw [this]; exact h0
    have hterm : ∀ i j : Fin (2 * r + k + 1), Hpk k r i j * z j =
        if (i = j ∧ r ≤ i.val ∧ i.val < r + k) then z i else 0 := by
      intro i j
      have hi := i.isLt
      have hj' := j.isLt
      by_cases hj : r ≤ j.val ∧ j.val ≤ r + k
      · by_cases hjl : j.val = r + k
        · rw [hz0 j hjl, mul_zero]
          symm; rw [if_neg]
          rintro ⟨h, _, h3⟩; subst h; omega
        · have hH : Hpk k r i j = if i = j then 1 else 0 := by
            unfold Hpk
            split_ifs <;> first | rfl | (exfalso; (try simp [Fin.ext_iff] at *); omega)
          rw [hH]
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, one_mul, if_pos ⟨rfl, hj.1, by omega⟩]
          · rw [if_neg hij, zero_mul, if_neg]
            rintro ⟨h, _⟩; exact hij h
      · rw [hz1 j (by omega), mul_zero]
        symm; rw [if_neg]
        rintro ⟨h, h2, h3⟩; subst h; omega
    have hHz : ∀ i, (Hpk k r *ᵥ z) i = if r ≤ i.val ∧ i.val < r + k then z i else 0 := by
      intro i
      simp only [Matrix.mulVec, dotProduct, hterm, ite_and]
      rw [Finset.sum_ite_eq]
      simp
    have hT : 0 ≤ (herm (Hpk k r) z z).re := by
      unfold herm dotProduct
      simp only [hHz]
      rw [Complex.re_sum]
      apply Finset.sum_nonneg
      intro i _
      split_ifs
      · simp [Complex.mul_re]
        nlinarith [sq_nonneg (z i).re, sq_nonneg (z i).im]
      · simp
    unfold Tz at hz2
    linarith
  have hextC : ∀ c : Fin (2 * 0 + k) → Fin r → ℂ, Cstr z (extC z c) := by
    intro c
    have hne : hb z (Fin.last (2 * 0 + k)) ≠ 0 := by
      classical
      obtain ⟨hz1, hz2⟩ := hz
      have hev : (U.eB k r 0 (Sum.inl (Sum.inr (Fin.last (2 * 0 + k))))).val = r + k := by
        simp only [U.eB, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.coe_castAdd, Fin.coe_natAdd, Fin.val_last]
        omega
      have hHk : hb z (Fin.last (2 * 0 + k)) = - z (U.eB k r 0 (Sum.inl (Sum.inr (Fin.last (2 * 0 + k))))) := by
        simp only [hb, yb, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (Fin.last (2 * 0 + k))]
        · simp [Hpk]
        · intro j _ hj
          have : Hpk k 0 (Fin.last (2 * 0 + k)) j = 0 := by
            unfold Hpk
            split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; rename_i h; exact hj h.2.2.symm) | (exfalso; rename_i h; exact hj h.symm)
          simp [this]
        · simp
      intro h0
      rw [hHk, neg_eq_zero] at h0
      have hz0 : ∀ i : Fin (2 * r + k + 1), i.val = r + k → z i = 0 := by
        intro i hi
        have : i = U.eB k r 0 (Sum.inl (Sum.inr (Fin.last (2 * 0 + k)))) := Fin.ext (by rw [hev]; exact hi)
        rw [this]; exact h0
      have hterm : ∀ i j : Fin (2 * r + k + 1), Hpk k r i j * z j =
          if (i = j ∧ r ≤ i.val ∧ i.val < r + k) then z i else 0 := by
        intro i j
        have hi := i.isLt
        have hj' := j.isLt
        by_cases hj : r ≤ j.val ∧ j.val ≤ r + k
        · by_cases hjl : j.val = r + k
          · rw [hz0 j hjl, mul_zero]
            symm; rw [if_neg]
            rintro ⟨h, _, h3⟩; subst h; omega
          · have hH : Hpk k r i j = if i = j then 1 else 0 := by
              unfold Hpk
              split_ifs <;> first | rfl | (exfalso; (try simp [Fin.ext_iff] at *); omega)
            rw [hH]
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl, one_mul, if_pos ⟨rfl, hj.1, by omega⟩]
            · rw [if_neg hij, zero_mul, if_neg]
              rintro ⟨h, _⟩; exact hij h
        · rw [hz1 j (by omega), mul_zero]
          symm; rw [if_neg]
          rintro ⟨h, h2, h3⟩; subst h; omega
      have hHz : ∀ i, (Hpk k r *ᵥ z) i = if r ≤ i.val ∧ i.val < r + k then z i else 0 := by
        intro i
        simp only [Matrix.mulVec, dotProduct, hterm, ite_and]
        rw [Finset.sum_ite_eq]
        simp
      have hT : 0 ≤ (herm (Hpk k r) z z).re := by
        unfold herm dotProduct
        simp only [hHz]
        rw [Complex.re_sum]
        apply Finset.sum_nonneg
        intro i _
        split_ifs
        · simp [Complex.mul_re]
          nlinarith [sq_nonneg (z i).re, sq_nonneg (z i).im]
        · simp
      unfold Tz at hz2
      linarith
    classical
    unfold Cstr
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply, Pi.zero_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [extC, Fin.lastCases_castSucc, Fin.lastCases_last, lastRow]
    have hne' : (starRingEnd ℂ) (hb z (Fin.last (2 * 0 + k))) ≠ 0 := by simpa using hne
    simp [map_div₀, map_neg, map_sum, map_mul, Complex.conj_conj, Complex.star_def]
    field_simp
    ring
  classical
  have hne' : (starRingEnd ℂ) (hb z (Fin.last (2 * 0 + k))) ≠ 0 := by simpa using hne
  constructor
  · intro hC
    funext v a
    refine Fin.lastCases ?_ ?_ v
    · have h1 := congrFun hC a
      simp only [Cstr, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply, Pi.zero_apply] at h1
      rw [Fin.sum_univ_castSucc] at h1
      have h2 := congrArg (starRingEnd ℂ) h1
      simp [map_add, map_sum, map_mul, Complex.conj_conj] at h2
      simp only [extC, Fin.lastCases_last, lastRow]
      field_simp
      linear_combination h2
    · intro i
      simp [extC]
  · intro h
    rw [h]
    exact hextC _

