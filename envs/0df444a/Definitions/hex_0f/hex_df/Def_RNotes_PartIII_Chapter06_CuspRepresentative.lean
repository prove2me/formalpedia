-- Prove2me | Definitions.hex_0f.hex_df.Def_RNotes_PartIII_Chapter06_CuspRepresentative
-- name    : RNotes_PartIII_Chapter06_CuspRepresentative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:40:17.142686+00:00
-- url     : https://prove2.me/theorems/0fdf082b-5b6e-53f1-8c4f-5e5504a24fde
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.CuspRepresentative
-- statement:
--   Support module `RNotes.PartIII.Chapter06.CuspRepresentative` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.CuspRepresentative of the rnote repository at 10f18208.

import Definitions.hex_b2.hex_7f.Def_RNotes_PartIII_Chapter06_EtaProductPhase
import Definitions.hex_db.hex_ae.Def_RNotes_PartIII_Chapter06_DedekindInverse

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.CuspRepresentative
open Complex

def representative (k : ℕ) (H : ℤ) : ℕ := (H % k).toNat

theorem representative_cast {k : ℕ} (hk : 0 < k) (H : ℤ) :
    (representative k H : ℤ) = H % k :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hk.ne'))

theorem representative_lt {k : ℕ} (hk : 0 < k) (H : ℤ) : representative k H < k := by
  have he := Int.emod_lt_of_pos H (show (0 : ℤ) < k by exact_mod_cast hk)
  rw [← representative_cast hk H] at he
  exact_mod_cast he

theorem representative_decomposition {k : ℕ} (hk : 0 < k) (H : ℤ) :
    H = (representative k H : ℤ) + (k : ℤ) * (H / k) := by
  rw [representative_cast hk H]
  exact (Int.emod_add_mul_ediv H k).symm

theorem representative_negative_inverse {h k : ℕ} (hk : 0 < k) {H : ℤ}
    (hH : (k : ℤ) ∣ (h : ℤ) * H + 1) : h * representative k H + 1 ≡ 0 [MOD k] := by
  have hd := dvd_sub hH (dvd_mul_right (k : ℤ) ((h : ℤ) * (H / k)))
  have he : (h : ℤ) * H + 1 - (k : ℤ) * ((h : ℤ) * (H / k)) =
      (h : ℤ) * representative k H + 1 := by
    linear_combination (h : ℤ) * representative_decomposition hk H
  rw [he] at hd
  apply Nat.modEq_zero_iff_dvd.mpr
  exact_mod_cast hd

theorem q_translate_int (n : ℤ) (z : ℂ) : EtaProductPhase.q (z + n) = EtaProductPhase.q z := by
  have hp : Function.Periodic EtaProductPhase.q (1 : ℂ) := EtaProductPhase.q_T
  simpa using hp.int_mul n z

theorem dual_decomposition {k : ℕ} (hk : 0 < k) (H : ℤ) (z : ℂ) :
    ((H : ℂ) + I / z) / k = ((representative k H : ℂ) + I / z) / k + ((H / k : ℤ) : ℂ) := by
  have he : (H : ℂ) = (representative k H : ℂ) + (k : ℂ) * ((H / k : ℤ) : ℂ) := by
    exact_mod_cast representative_decomposition hk H
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [he]
  field_simp
  ring

theorem q_dual_int (H : ℤ) (k : ℕ) (z : ℂ) :
    EtaProductPhase.q (((H : ℂ) + I / z) / k) =
      exp (2 * (Real.pi : ℂ) * I * H / k - 2 * (Real.pi : ℂ) / (k * z)) := by
  unfold EtaProductPhase.q
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The source transformed Euler parameter is independent of the integer
representative H, including negative choices. -/
theorem q_dual_representative {k : ℕ} (hk : 0 < k) (H : ℤ) (z : ℂ) :
    exp (2 * (Real.pi : ℂ) * I * H / k - 2 * (Real.pi : ℂ) / (k * z)) =
      exp (2 * (Real.pi : ℂ) * I * representative k H / k - 2 * (Real.pi : ℂ) / (k * z)) := by
  rw [← q_dual_int, dual_decomposition hk H z, q_translate_int]
  simpa only [Int.cast_natCast] using q_dual_int (representative k H) k z

end RNotes.PartIII.Chapter06.CuspRepresentative


