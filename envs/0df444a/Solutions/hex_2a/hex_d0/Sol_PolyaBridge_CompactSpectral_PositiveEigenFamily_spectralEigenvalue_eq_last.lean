-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.PositiveEigenFamily.spectralEigenvalue_eq_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:56.443038+00:00
-- url     : https://prove2.me/submissions/6c141f88-f1e3-4ced-99d1-e48a1a007b8d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_fb.hex_57.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_last_isGreatest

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
variable {T : H →L[ℝ] H} {j : ℕ}
namespace PolyaBridge.CompactSpectral.PositiveEigenFamily
theorem _root_.solution (f : PositiveEigenFamily T j) (hj : 0 < j) :
    spectralEigenvalue T j = f.values (j - 1) :=
  (f.last_isGreatest hj).csSup_eq
end PolyaBridge.CompactSpectral.PositiveEigenFamily
