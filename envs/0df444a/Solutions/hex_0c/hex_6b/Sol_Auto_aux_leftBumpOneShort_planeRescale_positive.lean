-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_planeRescale_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:28.341787+00:00
-- url     : https://prove2.me/submissions/a7c1a55e-d76c-4e2d-84ef-35753a4ef59e

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (Psi : RealPlane → ℝ)
    (hpos : ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * Psi v)
    {t : ℝ} (ht : 0 < t) :
    ∀ g : ℝ → ℝ, aux_bounded g →
      0 ≤ ∫ v : RealPlane, g v.1 * g v.2 * aux_planeRescale t Psi v := by
  intro g hg
  let gt : ℝ → ℝ := fun x => g (t * x)
  have hgt : aux_bounded gt := by
    constructor
    · exact hg.1.comp (by fun_prop)
    · apply hg.2.subset
      rintro y ⟨x, rfl⟩
      exact ⟨t * x, rfl⟩
  let F : RealPlane → ℝ := fun q => gt q.1 * gt q.2 * Psi q
  have hbase : 0 ≤ ∫ q : RealPlane, F q := by
    simpa [F] using hpos gt hgt
  have hformula : (fun v : RealPlane => g v.1 * g v.2 * aux_planeRescale t Psi v) =
      fun v : RealPlane => t⁻¹ ^ 2 * F (t⁻¹ • v) := by
    funext v
    have hscalev : t⁻¹ • v = (t⁻¹ * v.1, t⁻¹ * v.2) := rfl
    rw [hscalev]
    dsimp [aux_planeRescale, F, gt]
    field_simp [ne_of_gt ht]
  rw [hformula, integral_const_mul, Measure.integral_comp_inv_smul]
  norm_num [Module.finrank_prod]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
  exact hbase
end Auto
