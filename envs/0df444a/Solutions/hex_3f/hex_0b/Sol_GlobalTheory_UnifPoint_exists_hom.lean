-- Prove2me | solution 1 for GlobalTheory.UnifPoint.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:59:24.328867+00:00
-- url     : https://prove2.me/submissions/787c3e8f-1c06-4745-8d1d-05c1312c998b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfPeriod
import Definitions.hex_05.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPullCubicalOfIso
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_67.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqIffIsometry
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.UnifPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {g : ℕ}
namespace GlobalTheory.UnifPoint
theorem _root_.solution (hT : ThetaUnifAV) (hA : HomAlg) (Q Q' : Out.PolAV (Sp ℂ)) (hg : Q'.g = Q.g)
    {e : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ Q.A)} {e' : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ Q'.A)}
    (he : ∀ (g₀ : ℕ) (u : HolUnif Q.A Q.L g₀), ∃ h : (Fin g₀ → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ z, e (h z) = u.ex z)
    (he' : ∀ (g₀ : ℕ) (u : HolUnif Q'.A Q'.L g₀), ∃ h : (Fin g₀ → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ z, e' (h z) = u.ex z)
    (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hF : ∀ z, e z = 1 → e' (F z) = 1) :
    ∃ α : Q.A ⟶ Q'.A, IsMonHom α ∧ ∀ z, e' (F z) = e z ≫ α := by
  obtain ⟨r, hr⟩ := Q.rigid
  obtain ⟨r', hr'⟩ := Q'.rigid
  obtain ⟨u, -⟩ := hT Q r hr
  obtain ⟨u₁, -⟩ := hT Q' r' hr'
  have u' : HolUnif Q'.A Q'.L Q.g := hg ▸ u₁
  obtain ⟨h, hh⟩ := he _ u
  obtain ⟨h', hh'⟩ := he' _ u'
  obtain ⟨α, hα, hu⟩ := hA Q Q' Q.g u u' (h'.symm.toLinearMap ∘ₗ F ∘ₗ h.toLinearMap) rfl hg fun z hz =>
    (u'.ker _).1 (by
      rw [← hh']
      show e' (h' (h'.symm (F (h z)))) = 1
      rw [h'.apply_symm_apply]
      exact hF _ ((hh z).trans ((u.ker z).2 hz)))
  refine ⟨α, hα, fun z => ?_⟩
  have k := hu (h.symm z)
  rw [← hh', ← hh, h.apply_symm_apply] at k
  rw [← k]
  show _ = e' (h' (h'.symm (F (h (h.symm z)))))
  rw [h'.apply_symm_apply, h.apply_symm_apply]
end GlobalTheory.UnifPoint
