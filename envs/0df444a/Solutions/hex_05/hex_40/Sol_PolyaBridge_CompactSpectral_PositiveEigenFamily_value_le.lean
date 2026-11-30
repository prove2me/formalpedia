-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.PositiveEigenFamily.value_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:51.631162+00:00
-- url     : https://prove2.me/submissions/7ccc6dc9-9223-4571-90ef-fd145d0f0ca2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_03.hex_95.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_norm_sq_eq_one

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
theorem _root_.solution (f : PositiveEigenFamily T n) {i j : ℕ}
    (hi : i < n) (hj : j < n) (hij : i ≤ j) : f.values j ≤ f.values i := by
  have h := f.maximal i hi (f.vectors j) (by
    intro l hl
    have hlj : l ≠ j := (lt_of_lt_of_le hl hij).ne
    rw [f.orthogonal l (hl.trans hi) j hj, if_neg hlj])
  rw [f.eigenvector j hj, real_inner_smul_left,
    real_inner_self_eq_norm_sq, f.norm_sq_eq_one hj, mul_one, mul_one] at h
  exact h
end PolyaBridge.CompactSpectral.PositiveEigenFamily
