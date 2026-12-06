-- Prove2me | Definitions.hex_ce.hex_68.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_WatsonProductFinitePart
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_WatsonProductFinitePart
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:42:41.901031+00:00
-- url     : https://prove2.me/theorems/ce680b2a-95ec-5316-aaf3-76292f02c6c5
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_WatsonProductFinitePart
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_WatsonProductFinitePart` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_WatsonProductFinitePart of the rnote repository at 10f18208.

import Definitions.hex_81.hex_31.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_FinitePart

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. The actual theta-product side of the Watson finite part. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology
open RNotes.PartIII.Basic.QSeries

noncomputable def pochSym212 (Q s : ℂ) : ℂ :=
  qPochhammerInf (Q * s) Q * qPochhammerInf (Q / s) Q

theorem thetaPair_head212 (Q s : ℂ) (hQ : ‖Q‖ < 1) :
    thetaPair212 Q s = (1 - s) * pochSym212 Q s := by
  unfold thetaPair212 pochSym212
  rw [poch_head212 Q s hQ]
  ring

theorem pochSym_hasDerivAt_zero212 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    HasDerivAt (pochSym212 Q) 0 1 := by
  apply hasDerivAt_zero_of_inv_symmetry212
  · exact ((poch_differentiable212 Q hQ (Q * 1)).comp 1
      ((differentiableAt_const Q).mul differentiableAt_id)).mul
      ((poch_differentiable212 Q hQ (Q / 1)).comp 1
        ((differentiableAt_const Q).div differentiableAt_id (by norm_num)))
  · intro s hs
    unfold pochSym212
    have h1 : Q * s⁻¹ = Q / s := by ring
    have h2 : Q / s⁻¹ = Q * s := by simp
    rw [h1, h2, mul_comm]

noncomputable def watsonRegularizer212 (Q z s : ℂ) : ℂ :=
  pochSym212 Q s * thetaPair212 Q (z * s) * thetaPair212 Q (z ^ 2 * s) /
    (qPochhammerInf Q Q ^ 2 * thetaPair212 Q z * thetaPair212 Q (z ^ 2))

theorem watsonRegularizer_hasDerivAt212 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ∀ m : ℤ, z ≠ Q ^ m) (hz2 : ∀ m : ℤ, z ^ 2 ≠ Q ^ m) :
    HasDerivAt (watsonRegularizer212 Q z)
      (-thetaLog212 Q z - thetaLog212 Q (z ^ 2)) 1 := by
  have hE : qPochhammerInf Q Q ≠ 0 := RNotes.eulerPochhammerInfinity_ne_zero Q hQ
  have hB1 := thetaPair_ne_zero212 Q z hQ hQ0 hz0 hz
  have hB2 := thetaPair_ne_zero212 Q (z ^ 2) hQ hQ0 (pow_ne_zero 2 hz0) hz2
  have hzder : HasDerivAt (fun s : ℂ => z * s) z 1 := by
    first | exact (hasDerivAt_id (1 : ℂ)).const_mul z | (have hsimpa_aux := (hasDerivAt_id (1 : ℂ)).const_mul z; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id (1 : ℂ)).const_mul z; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id (1 : ℂ)).const_mul z) | simpa only [mul_one] using (hasDerivAt_id (1 : ℂ)).const_mul z
  have hz2der : HasDerivAt (fun s : ℂ => z ^ 2 * s) (z ^ 2) 1 := by
    first | exact (hasDerivAt_id (1 : ℂ)).const_mul (z ^ 2) | (have hsimpa_aux := (hasDerivAt_id (1 : ℂ)).const_mul (z ^ 2); simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id (1 : ℂ)).const_mul (z ^ 2); simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id (1 : ℂ)).const_mul (z ^ 2)) | simpa only [mul_one] using (hasDerivAt_id (1 : ℂ)).const_mul (z ^ 2)
  have hb1 : HasDerivAt (thetaPair212 Q) (deriv (thetaPair212 Q) z) (z * 1) := by
    simpa only [mul_one] using (thetaPair_differentiableAt212 Q z hQ hz0).hasDerivAt
  have hb2 : HasDerivAt (thetaPair212 Q) (deriv (thetaPair212 Q) (z ^ 2)) (z ^ 2 * 1) := by
    simpa only [mul_one] using
      (thetaPair_differentiableAt212 Q (z ^ 2) hQ (pow_ne_zero 2 hz0)).hasDerivAt
  have h1 := hb1.comp 1 hzder
  have h2 := hb2.comp 1 hz2der
  have h := (((pochSym_hasDerivAt_zero212 Q hQ).mul h1).mul h2).div_const
    (qPochhammerInf Q Q ^ 2 * thetaPair212 Q z * thetaPair212 Q (z ^ 2))
  convert h using 1 <;> (try rfl)
  simp only [Function.comp_apply, Pi.mul_apply, pochSym212, mul_one, div_one, zero_mul, zero_add]
  unfold thetaLog212
  rw [logDeriv_apply, logDeriv_apply]
  field_simp [hE, hB1, hB2]
  try ring

theorem watsonRegularizer_one212 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ∀ m : ℤ, z ≠ Q ^ m) (hz2 : ∀ m : ℤ, z ^ 2 ≠ Q ^ m) :
    watsonRegularizer212 Q z 1 = 1 := by
  have hE : qPochhammerInf Q Q ≠ 0 := RNotes.eulerPochhammerInfinity_ne_zero Q hQ
  have hB1 := thetaPair_ne_zero212 Q z hQ hQ0 hz0 hz
  have hB2 := thetaPair_ne_zero212 Q (z ^ 2) hQ hQ0 (pow_ne_zero 2 hz0) hz2
  simp only [watsonRegularizer212, pochSym212, mul_one, div_one]
  field_simp [hE, hB1, hB2]
  try ring

/-- This is the actual product quotient in the proved Watson identity. -/
theorem watsonProduct_finitePart212 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ∀ m : ℤ, z ≠ Q ^ m) (hz2 : ∀ m : ℤ, z ^ 2 ≠ Q ^ m) :
    Tendsto (fun s : ℂ => 1 / (1 - s) -
      (thetaPair212 Q z * thetaPair212 Q (z ^ 2) * qPochhammerInf Q Q ^ 2) /
        (thetaPair212 Q s * thetaPair212 Q (z * s) * thetaPair212 Q (z ^ 2 * s)))
      (𝓝[≠] (1 : ℂ)) (𝓝 (thetaLog212 Q z + thetaLog212 Q (z ^ 2))) := by
  have hK := watsonRegularizer_hasDerivAt212 Q z hQ hQ0 hz0 hz hz2
  have hK1 := watsonRegularizer_one212 Q z hQ hQ0 hz0 hz hz2
  have ht := finitePart_from_derivative212 hK hK1
  have hKn : ∀ᶠ s in 𝓝 (1 : ℂ), watsonRegularizer212 Q z s ≠ 0 :=
    hK.continuousAt.tendsto.eventually
      (isOpen_compl_singleton.mem_nhds (by rw [hK1]; norm_num))
  have hE : qPochhammerInf Q Q ≠ 0 := RNotes.eulerPochhammerInfinity_ne_zero Q hQ
  have hB1 := thetaPair_ne_zero212 Q z hQ hQ0 hz0 hz
  have hB2 := thetaPair_ne_zero212 Q (z ^ 2) hQ hQ0 (pow_ne_zero 2 hz0) hz2
  have hC : qPochhammerInf Q Q ^ 2 * thetaPair212 Q z * thetaPair212 Q (z ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hE) hB1) hB2
  have ht' : Tendsto (fun s : ℂ => 1 / (1 - s) -
      1 / ((1 - s) * watsonRegularizer212 Q z s)) (𝓝[≠] (1 : ℂ))
      (𝓝 (thetaLog212 Q z + thetaLog212 Q (z ^ 2))) := by
    simpa only [neg_sub, sub_neg_eq_add, add_comm] using ht
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin, hKn.filter_mono nhdsWithin_le_nhds] with s hs1 hsK
  have hs1' : s ≠ 1 := hs1
  have hs : 1 - s ≠ 0 := sub_ne_zero.mpr hs1'.symm
  have hN : pochSym212 Q s * thetaPair212 Q (z * s) * thetaPair212 Q (z ^ 2 * s) ≠ 0 := by
    intro hzero
    apply hsK
    simp only [watsonRegularizer212, hzero, zero_div]
  obtain ⟨hAB, hBB⟩ := mul_ne_zero_iff.mp hN
  obtain ⟨hA, hBA⟩ := mul_ne_zero_iff.mp hAB
  rw [thetaPair_head212 Q s hQ]
  unfold watsonRegularizer212
  field_simp [hC, hN, hs, hA, hBA, hBB, hE, hB1, hB2]
  try ring

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


