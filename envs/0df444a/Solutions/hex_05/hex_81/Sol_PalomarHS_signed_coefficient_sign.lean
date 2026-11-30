-- Prove2me | solution 1 for PalomarHS.signed_coefficient_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:08.485495+00:00
-- url     : https://prove2.me/submissions/dbe1c42a-fc6b-45b5-a72c-d6ea17ce4296

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
import Theorems.hex_c2.hex_de.Thm_HsVirial_abs_integral_hardSphereOmega_eq_integral_abs
import Theorems.hex_94.hex_1a.Thm_HsVirial_integral_hardSphereOmega_eq_sign_mul_abs


set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory
namespace PalomarHS
theorem _root_.solution
    {k d : Nat} (hk : 2 ≤ k) :
    let _ : NeZero k := ⟨by omega⟩
    hardSphereBk (k := k) (d := d) =
      (-1 : ℝ) ^ (k - 1) * |hardSphereBk (k := k) (d := d)| := by
  let _ : NeZero k := ⟨by omega⟩
  have hfacpos : 0 < (k.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos k)
  have habs :
      |hardSphereBk (k := k) (d := d)| =
        (k.factorial : ℝ)⁻¹ *
          ∫ r : HardSphereConfiguration k d, |hardSphereOmega r| := by
    unfold hardSphereBk
    rw [abs_mul, abs_inv, abs_of_pos hfacpos,
      abs_integral_hardSphereOmega_eq_integral_abs]
  calc
    hardSphereBk (k := k) (d := d) =
        (k.factorial : ℝ)⁻¹ *
          ∫ r : HardSphereConfiguration k d, hardSphereOmega r := rfl
    _ = (k.factorial : ℝ)⁻¹ *
          ((-1 : ℝ) ^ (k - 1) *
            ∫ r : HardSphereConfiguration k d, |hardSphereOmega r|) := by
      rw [integral_hardSphereOmega_eq_sign_mul_abs]
    _ = (-1 : ℝ) ^ (k - 1) *
          ((k.factorial : ℝ)⁻¹ *
            ∫ r : HardSphereConfiguration k d, |hardSphereOmega r|) := by
      ring
    _ = (-1 : ℝ) ^ (k - 1) *
          |hardSphereBk (k := k) (d := d)| := by
      rw [habs]
end PalomarHS
