-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.inverseSpectralEigenvalue_tendsto_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:48:33.92128+00:00
-- url     : https://prove2.me/submissions/132f1bba-79ef-40dd-aea7-7525047a53b6

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_c8.hex_87.Thm_PolyaBridge_SpectralDiscrete_reciprocal_spectralEigenvalue_tendsto_atTop

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralDiscrete
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite
namespace PolyaBridge.SpectralDiscrete
theorem _root_.solution :
    Tendsto (CompactSpectral.inverseSpectralEigenvalue T) atTop (𝓝 (⊤ : ENNReal)) := by
  change Tendsto (fun j => ENNReal.ofReal (1 / CompactSpectral.spectralEigenvalue T j))
    atTop (𝓝 (⊤ : ENNReal))
  simp_rw [one_div]
  exact ENNReal.tendsto_ofReal_nhds_top.mpr
    (reciprocal_spectralEigenvalue_tendsto_atTop hCompact hSymmetric hPositive hInfinite)
end PolyaBridge.SpectralDiscrete
