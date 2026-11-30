-- Prove2me | solution 1 for PolyaBridge.SpectralMinmax.form_minmax_eq_inverse_spectral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:34.804706+00:00
-- url     : https://prove2.me/submissions/c538be42-1963-4be5-9d40-dd859c6e290f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f5.hex_18.Thm_PolyaBridge_CompactSpectral_exists_positive_eigenfamily
public import Theorems.hex_2a.hex_d0.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_eq_last
public import Theorems.hex_87.hex_4d.Thm_PolyaBridge_CoerciveForm_formInverse_symmetric
public import Theorems.hex_7e.hex_1e.Thm_PolyaBridge_CoerciveForm_formInverse_strictPositive
public import Theorems.hex_f5.hex_21.Thm_PolyaBridge_CoerciveForm_formInverse_compact
public import Theorems.hex_b1.hex_1e.Thm_PolyaBridge_SpectralMinmax_minmax_eq_reciprocal_of_eigenfamily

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
open PolyaBridge PolyaBridge.SpectralMinmax
open Set
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.SpectralMinmax
theorem _root_.solution (J : V →L[ℝ] H)
    (hJ : Function.Injective J) (hJdense : DenseRange J) (hJcompact : IsCompactOperator J)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (hSym : ∀ u v, B u v = B v u) (hInfinite : ¬ Module.Finite ℝ H)
    {j : ℕ} (hj : 0 < j) :
    CoreMinmax.formMinmaxOn B J ⊤ j =
      ENNReal.ofReal ((CompactSpectral.spectralEigenvalue (CoerciveForm.formInverse J B hB) j)⁻¹) := by
  have hCompact := CoerciveForm.formInverse_compact J hJcompact B hB
  have hSymmetric : ∀ x y : H,
      ⟪CoerciveForm.formInverse J B hB x, y⟫_ℝ =
        ⟪x, CoerciveForm.formInverse J B hB y⟫_ℝ :=
    CoerciveForm.formInverse_symmetric J B hB hSym
  have hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪CoerciveForm.formInverse J B hB x, x⟫_ℝ :=
    CoerciveForm.formInverse_strictPositive J hJdense B hB
  obtain ⟨f⟩ := CompactSpectral.exists_positive_eigenfamily
    hCompact hSymmetric hPositive hInfinite j
  calc
    CoreMinmax.formMinmaxOn B J ⊤ j = ENNReal.ofReal (1 / f.values (j - 1)) :=
      minmax_eq_reciprocal_of_eigenfamily J hJ B hB hSym hj f
    _ = ENNReal.ofReal ((CompactSpectral.spectralEigenvalue (CoerciveForm.formInverse J B hB) j)⁻¹) := by
      rw [f.spectralEigenvalue_eq_last hj, one_div]
end PolyaBridge.SpectralMinmax
