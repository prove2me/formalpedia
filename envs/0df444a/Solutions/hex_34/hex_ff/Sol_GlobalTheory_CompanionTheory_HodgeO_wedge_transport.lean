-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HodgeO.wedge_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:26.586519+00:00
-- url     : https://prove2.me/submissions/eec77059-7dfc-4d90-a4b1-5d5645e456f7

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e2.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeTransport
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgeO
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.HodgeO
theorem _root_.solution {M M' N N' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (B : M → M → N) (B' : M' → M' → N') (hB : ∀ a b, e₂ (B a b) = B' (e₁ a) (e₁ b))
    (h : ∃ e : ⋀[R]^2 M ≃ₗ[R] N, ∀ a b, e (exteriorPower.ιMulti R 2 ![a, b]) = B a b) :
    ∃ e : ⋀[R]^2 M' ≃ₗ[R] N', ∀ a b, e (exteriorPower.ιMulti R 2 ![a, b]) = B' a b := by
  obtain ⟨e, he⟩ := h
  refine ⟨(wedgeEquiv e₁.symm).trans (e.trans e₂), fun a b ↦ ?_⟩
  have k : wedgeEquiv e₁.symm (exteriorPower.ιMulti R 2 ![a, b]) =
      exteriorPower.ιMulti R 2 ![e₁.symm a, e₁.symm b] := by
    refine (exteriorPower.map_apply_ιMulti _ _).trans (congrArg _ ?_)
    funext i
    fin_cases i <;> rfl
  simp only [LinearEquiv.trans_apply]
  rw [k, he, hB, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
end GlobalTheory.CompanionTheory.HodgeO
