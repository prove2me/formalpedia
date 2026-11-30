-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.inverseSpectralEigenvalue_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:46:48.494578+00:00
-- url     : https://prove2.me/submissions/798fc059-6cf3-4db3-8e57-2f3a9cada566

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CompactSpectral
theorem _root_.solution (T : H →L[ℝ] H) (j : ℕ) :
    inverseSpectralEigenvalue T j < ⊤ := ENNReal.ofReal_lt_top
end PolyaBridge.CompactSpectral
