-- Prove2me | solution 1 for PolyaBridge.SpectralDiscrete.every_positive_eigenvalue_is_indexed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:44.231131+00:00
-- url     : https://prove2.me/submissions/d365002d-c985-4a23-9989-64343d23973e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f5.hex_18.Thm_PolyaBridge_CompactSpectral_exists_positive_eigenfamily
public import Theorems.hex_2a.hex_d0.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_eq_last
public import Theorems.hex_b2.hex_c4.Thm_PolyaBridge_SpectralDiscrete_eigenfamily_value_eq_spectralEigenvalue
public import Theorems.hex_4f.hex_8e.Thm_PolyaBridge_SpectralDiscrete_eventually_spectralEigenvalue_lt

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
theorem _root_.solution {μ : ℝ} (hμ : 0 < μ)
    {x : H} (hx : x ≠ 0) (hTx : T x = μ • x) :
    ∃ j : ℕ, 0 < j ∧ CompactSpectral.spectralEigenvalue T j = μ := by
  by_contra hNo
  have hNoValue : ∀ j : ℕ, 0 < j → CompactSpectral.spectralEigenvalue T j ≠ μ := by
    intro j hj hEq
    exact hNo ⟨j, hj, hEq⟩
  obtain ⟨n, hnLt, hnPos⟩ :=
    ((eventually_spectralEigenvalue_lt hCompact hSymmetric hPositive hInfinite hμ).and
      (eventually_ge_atTop (1 : ℕ))).exists
  obtain ⟨f⟩ := CompactSpectral.exists_positive_eigenfamily
    hCompact hSymmetric hPositive hInfinite n
  have hValuesNe : ∀ i < n, f.values i ≠ μ := by
    intro i hi
    rw [← eigenfamily_value_eq_spectralEigenvalue f hi]
    exact hNoValue (i + 1) (by omega)
  have hOrth : ∀ i < n - 1, ⟪f.vectors i, x⟫_ℝ = 0 := by
    intro i hi
    have hiN : i < n := by omega
    have hSym := hSymmetric (f.vectors i) x
    rw [f.eigenvector i hiN, hTx, real_inner_smul_left, real_inner_smul_right] at hSym
    have hProduct : f.values i * ⟪f.vectors i, x⟫_ℝ =
        μ * ⟪f.vectors i, x⟫_ℝ := by
      simpa only [mul_comm] using hSym
    exact (mul_eq_mul_right_iff.mp hProduct).resolve_left (hValuesNe i hiN)
  have hUpper := f.maximal (n - 1) (by omega) x hOrth
  rw [hTx, real_inner_smul_left, real_inner_self_eq_norm_sq] at hUpper
  have hNormPos : 0 < ‖x‖ ^ 2 := by positivity
  have hμLe : μ ≤ f.values (n - 1) := le_of_mul_le_mul_right hUpper hNormPos
  rw [← f.spectralEigenvalue_eq_last (by omega : 0 < n)] at hμLe
  exact (not_le_of_gt hnLt) hμLe
end PolyaBridge.SpectralDiscrete
