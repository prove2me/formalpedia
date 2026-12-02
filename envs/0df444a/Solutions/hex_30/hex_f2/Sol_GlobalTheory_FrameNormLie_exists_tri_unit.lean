-- Prove2me | solution 1 for GlobalTheory.FrameNormLie.exists_tri_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:06:45.380638+00:00
-- url     : https://prove2.me/submissions/adc4f8b8-4561-4b2d-a4e9-f3d379514d93

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmTypeLetterFrameColumnDictionary
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TriangularFrameMovesPeriodBlockTriangular
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0CompLinear
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqOfImHermFormEq
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Theorems.hex_10.hex_73.Thm_GlobalTheory_FrameNormLie_im_diag_ortho
import Theorems.hex_ab.hex_a9.Thm_GlobalTheory_PerBor_det_of_support
import Theorems.hex_8e.hex_08.Thm_GlobalTheory_PerBor_inv_diag
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_PerBor_inv_support
import Theorems.hex_45.hex_5c.Thm_GlobalTheory_PerBor_moveMat_diag
import Theorems.hex_be.hex_a8.Thm_GlobalTheory_PerBor_moveMat_mulVec
import Theorems.hex_e4.hex_54.Thm_GlobalTheory_UnitFrames_unit_frame_eq_orthonormal_mul_triangular
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameNorm GlobalTheory.Reg
open scoped Matrix
open GlobalTheory GlobalTheory.FrameNormLie
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ}
namespace GlobalTheory.FrameNormLie
theorem _root_.solution {α : Type} [Fintype α] (X : Data E r) (idx : Fin g ≃ X.Ψ × Fin r) {t : Fin g → α}
    {w : Fin g → ℕ} (hinj : ∀ j j', t j = t j' → w j = w j' → j = j')
    (hs : ∀ b ∈ Bor X.Ψ r, Supp t w (PerBor.moveMat X.p0 idx b)) (x : Frame X.Ψ r) (hx : x ∈ X.dom)
    (hu : IsUnitFr X x) : ∃ T : Matrix (Fin g) (Fin g) ℂ, Supp t w T ∧ (∀ j, ‖T j j‖ = 1) ∧ ∀ v v',
      (hermForm (Matrix.diagonal (diagXi X idx)) (T *ᵥ perVec X idx x v) (T *ᵥ perVec X idx x v')).im =
        ((Algebra.trace ℚ E (-X.ξ0 * herm X.Gm v v') : ℚ) : ℝ) := by
  obtain ⟨x₀, b, hb, hgr, hb1, rfl⟩ :=
    (UnitFrames.unit_frame_eq_orthonormal_mul_triangular E r X.p0 X.Ψ X.Gm X.Gm_herm).1 x hx hu
  have h1 : ∀ j, ‖PerBor.moveMat X.p0 idx b j j‖ = 1 := fun j => by
    rw [PerBor.moveMat_diag _ idx hb]
    split_ifs
    · exact hb1 _ _
    · rw [norm_inv, hb1, inv_one]
  have hd : IsUnit (PerBor.moveMat X.p0 idx b).det := by
    rw [PerBor.det_of_support t w hinj _ (hs b hb), isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun j _ => by
      rw [← norm_ne_zero_iff, h1]; exact one_ne_zero
  have h2 : ∀ v, (PerBor.moveMat X.p0 idx b)⁻¹ *ᵥ perVec X idx (rmul x₀ b) v = perVec X idx x₀ v := fun v => by
    rw [PerBor.moveMat_mulVec X.p0 idx hb X.Gm x₀ v (perVec X idx x₀ v) (perVec X idx (rmul x₀ b) v)
      (fun _ => rfl) (fun _ => rfl), Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
  refine ⟨(PerBor.moveMat X.p0 idx b)⁻¹, PerBor.inv_support t w _ hd (hs b hb), fun j => ?_, fun v v' => ?_⟩
  · rw [PerBor.inv_diag t w hinj _ hd (hs b hb), norm_inv, h1, inv_one]
  · rw [h2, h2, im_diag_ortho X idx x₀ hgr]
end GlobalTheory.FrameNormLie
