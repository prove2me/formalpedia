-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.spectralEigenvalue_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:52.541937+00:00
-- url     : https://prove2.me/submissions/b5d37ac9-6f8f-4fb2-bf29-66b12676ac18

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f5.hex_18.Thm_PolyaBridge_CompactSpectral_exists_positive_eigenfamily
public import Theorems.hex_47.hex_46.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_pos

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
theorem _root_.solution {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T)
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
    (hInfinite : ¬ Module.Finite ℝ H) {j : ℕ} (hj : 0 < j) :
    0 < spectralEigenvalue T j := by
  obtain ⟨f⟩ := exists_positive_eigenfamily hCompact hSymmetric hPositive hInfinite j
  exact f.spectralEigenvalue_pos hj
end PolyaBridge.CompactSpectral
