-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_finrank_gradedPiece_39793e9b1486
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:33:51.397547+00:00
-- url     : https://prove2.me/submissions/1a33e4ab-0963-434f-9d4f-f2964126b39c

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Theorems.hex_af.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mem_mIdealOver_iff_b68b6358d71b
import Theorems.hex_9b.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_finrank_eq_beef6e4ea699
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
theorem _root_.solution [Fintype K] (y : (Σ k, ι k) → Ω) (d : K → ℕ) :
    Module.finrank F (NumbersDVR.gradedPiece (mIdealOver F y) d) = Module.finrank F (vals F y d) := by
  set V := weightedHomogeneousSubmodule F (NumbersDVR.blockWeight ι) d
  let P := mIdealOver F y
  let f₁ : V →ₗ[F] MvPolynomial (Σ k, ι k) F ⧸ P := (Ideal.Quotient.mkₐ F P).toLinearMap ∘ₗ V.subtype
  let f₂ : V →ₗ[F] Ω := (aeval y).toLinearMap ∘ₗ V.subtype
  have hr₁ : LinearMap.range f₁ = NumbersDVR.gradedPiece P d := by
    rw [NumbersDVR.gradedPiece, LinearMap.range_comp, Submodule.range_subtype]
  have hr₂ : LinearMap.range f₂ = vals F y d := by
    rw [vals, LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker f₁ = LinearMap.ker f₂ := by
    ext ⟨v, hv⟩
    simp only [LinearMap.mem_ker, f₁, f₂, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_mIdealOver_iff y ((mem_weightedHomogeneousSubmodule _ _ _ _).mp hv)
  have e₁ := ((f₁.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans
    f₂.quotKerEquivRange).finrank_eq
  rw [hr₁, hr₂] at e₁
  exact e₁
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
