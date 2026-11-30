-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.PositiveEigenFamily.norm_sq_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:03.775851+00:00
-- url     : https://prove2.me/submissions/b09c3df7-01fe-48cf-9616-1be7f0b64bfe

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
open PolyaBridge.CompactSpectral.PositiveEigenFamily
variable {T : H →L[ℝ] H} {n : ℕ}
namespace PolyaBridge.CompactSpectral.PositiveEigenFamily
theorem _root_.solution (f : PositiveEigenFamily T n) {i : ℕ} (hi : i < n) :
    ‖f.vectors i‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, f.orthogonal i hi i hi, if_pos rfl]
end PolyaBridge.CompactSpectral.PositiveEigenFamily
