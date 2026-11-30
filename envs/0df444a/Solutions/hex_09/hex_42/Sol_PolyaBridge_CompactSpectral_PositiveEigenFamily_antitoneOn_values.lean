-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.PositiveEigenFamily.antitoneOn_values
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:50.806897+00:00
-- url     : https://prove2.me/submissions/3af0a984-364b-4b69-aacd-f39235c72dbf

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_05.hex_40.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_value_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open PolyaBridge.CompactSpectral.PositiveEigenFamily
variable {T : H →L[ℝ] H} {n : ℕ}
namespace PolyaBridge.CompactSpectral.PositiveEigenFamily
theorem _root_.solution (f : PositiveEigenFamily T n) :
    AntitoneOn f.values (Iio n) := by
  intro i hi j hj hij
  exact f.value_le hi hj hij
end PolyaBridge.CompactSpectral.PositiveEigenFamily
