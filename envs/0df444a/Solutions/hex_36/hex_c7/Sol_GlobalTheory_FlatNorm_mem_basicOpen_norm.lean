-- Prove2me | solution 1 for GlobalTheory.FlatNorm.mem_basicOpen_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:25:19.05805+00:00
-- url     : https://prove2.me/submissions/e6b79461-bc21-4f33-8fcd-c9391cdf69b6

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SecOnBasicOpenLocalization
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Theorems.hex_78.hex_0d.Thm_GlobalTheory_FlatNorm_isUnit_of_nm
import Theorems.hex_e9.hex_6f.Thm_GlobalTheory_FlatNorm_exists_preimage_le
import Theorems.hex_32.hex_bf.Thm_GlobalTheory_FlatNorm_resG_norm_free
import Theorems.hex_cc.hex_b1.Thm_GlobalTheory_FlatNorm_resG_norm
import Theorems.hex_6f.hex_a5.Thm_GlobalTheory_FiniteAmple_exists_finFree_app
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FlatNorm
open TopologicalSpace GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} (π : Y ⟶ X)
variable [IsFinite π] [Flat π] [IsLocallyNoetherian X]
namespace GlobalTheory.FlatNorm
theorem _root_.solution {V : X.Opens} (b : Γ(Y, π ⁻¹ᵁ V)) {x : X} (hx : x ∈ V) :
    x ∈ X.basicOpen (norm π V b) ↔ ∀ y, π y = x → y ∈ Y.basicOpen b := by
  constructor
  · rintro h y rfl
    obtain ⟨W, h₁, h₂, h₃, h₄⟩ := exists_finFree_app π h
    have hW := h₃.trans (X.basicOpen_le _)
    have u : IsUnit (resG X hW (norm π V b)) := by
      rw [← resG_resG (X.basicOpen_le _) h₃]
      exact (X.toRingedSpace.isUnit_res_basicOpen _).map _
    have u' := isUnit_of_nm h₄ ((resG_norm_free π b ⟨W, h₁, hW, h₄⟩) ▸ u)
    have e := (Y.basicOpen_res b _).symm.trans (Y.basicOpen_of_isUnit u')
    exact (e.ge h₂).2
  · intro h
    obtain ⟨O, hO, hle⟩ := exists_preimage_le π h
    have hW : O ⊓ V ≤ V := inf_le_right
    have h₃ : π ⁻¹ᵁ (O ⊓ V) ≤ Y.basicOpen b := (π.preimage_mono inf_le_left).trans hle
    have u : IsUnit (resG Y (π.preimage_mono hW) b) := by
      rw [← resG_resG (Y.basicOpen_le _) h₃]
      exact (Y.toRingedSpace.isUnit_res_basicOpen _).map _
    have u' := u.map (norm π _)
    rw [← resG_norm π hW] at u'
    have e := (X.basicOpen_res _ _).symm.trans (X.basicOpen_of_isUnit u')
    exact (e.ge ⟨hO, hx⟩).2
end GlobalTheory.FlatNorm
