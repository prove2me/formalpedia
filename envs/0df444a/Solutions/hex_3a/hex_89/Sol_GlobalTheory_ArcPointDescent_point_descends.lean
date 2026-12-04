-- Prove2me | solution 1 for GlobalTheory.ArcPointDescent.point_descends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:39:58.141774+00:00
-- url     : https://prove2.me/submissions/4ab58d86-720f-444d-a3e9-db9f0fc2af40

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_01.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationDataStatement
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Theorems.hex_ab.hex_4c.Thm_GlobalTheory_ArcPointDescent_exists_embedding
import Theorems.hex_16.hex_79.Thm_GlobalTheory_ArcPointDescent_cDvr_powerSeries
import Theorems.hex_34.hex_43.Thm_GlobalTheory_ArcPointDescent_exists_frac
import Theorems.hex_00.hex_1c.Thm_GlobalTheory_ArcPointDescent_exists_closure
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ArcPointDescent_traitData_desc
import Theorems.hex_4c.hex_7f.Thm_GlobalTheory_ArcPointDescent_point_eq
import Theorems.hex_89.hex_98.Thm_GlobalTheory_FixedPoint_defined_over_of_fixed
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
open GlobalTheory GlobalTheory.ArcPointDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l}
namespace GlobalTheory.ArcPointDescent
theorem _root_.solution : Laws → Laws2 → Laws3 → Laws4 → Laws5 → Laws6 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b : c.V W₀ →+* O') (a : ArcIn D l (c.V W₀).subtype O' b) (ϖ : O'), ArcBase O' ϖ → ∀ (R₁ : Type) [CommRing R₁] [IsDomain R₁] (g : PowerSeries O' →+* R₁) (y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c) (gam : FractionRing (PowerSeries O') →+* FractionRing R₁), (∀ r, gam (algebraMap (PowerSeries O') _ r) = algebraMap R₁ _ (g r)) → g.Finite → IsIntegrallyClosed R₁ → TraitData Y a g y₁ → ∃ y : Sp (FractionRing (PowerSeries O')) ⟶ Xo.XF c, spMap gam ≫ y = y₁ ∧ TraitData Y a (RingHom.id _) y := by
  intro h1 h2 h3 h4 h5 _ E _ _ _ H D l Xo c W₀ Y O' _ _ _ b a ϖ _ R₁ _ _ g y₁ gam hgam hg _ h
  have gi : Function.Injective g := fun x x' e => IsFractionRing.injective (PowerSeries O') (FractionRing (PowerSeries O'))
    (gam.injective (by rw [hgam, hgam, e]))
  have c₁ : CharZero (FractionRing O') := IsFractionRing.charZero_of_isFractionRing O'
  have c₂ : CharZero (PowerSeries O') := charZero_of_injective_ringHom (f := PowerSeries.C (R := O')) PowerSeries.C_injective
  have c₃ : CharZero (FractionRing (PowerSeries O')) := IsFractionRing.charZero_of_isFractionRing (PowerSeries O')
  let V := PowerSeries (FractionRing O')
  have hV : CDvr V := cDvr_powerSeries _
  let φ : PowerSeries O' →+* V := PowerSeries.map (algebraMap O' (FractionRing O'))
  have φi : Function.Injective φ := PowerSeries.map_injective _ (IsFractionRing.injective O' _)
  have hu : ¬ IsUnit (φ PowerSeries.X) := by
    rw [show φ PowerSeries.X = PowerSeries.X from PowerSeries.map_X _]
    exact PowerSeries.X_irreducible.not_isUnit
  obtain ⟨F, _, _, _, _, _⟩ := exists_closure V
  have Fi := FaithfulSMul.algebraMap_injective V F
  obtain ⟨ψ, ψi, hψ⟩ := exists_embedding g gi hg ((algebraMap V F).comp φ) (Fi.comp φi)
  obtain ⟨ka, hka⟩ := exists_frac ψ ψi
  have hka' : ∀ r, ka (algebraMap R₁ _ (g r)) = algebraMap V F (φ r) := fun r => (hka _).trans (hψ r)
  have inv : ∀ s : F →+* F, (∀ x, s (ka (gam x)) = ka (gam x)) → spMap s ≫ spMap ka ≫ y₁ = spMap ka ≫ y₁ := fun s hs => by
    rw [← Category.assoc, ← spMap_comp]
    refine point_eq h1 h2 h3 h4 h5 hg h hV φ φi hu _ _ (fun r => ?_) hka'
    rw [RingHom.comp_apply, ← hgam, hs, hgam, hka']
  letI := gam.toAlgebra
  letI := ka.toAlgebra
  letI := (ka.comp gam).toAlgebra
  have : IsScalarTower (FractionRing (PowerSeries O')) (FractionRing R₁) F := .of_algebraMap_eq' rfl
  obtain ⟨⟨y, hy, -⟩, -⟩ := (GlobalTheory.FixedPoint.defined_over_of_fixed (K₀ := FractionRing (PowerSeries O'))
    (K₁ := FractionRing R₁) (L := F)).2 _ y₁ fun s => inv s fun x => s.commutes x
  exact ⟨y, hy, traitData_desc gam hgam hg h y hy⟩
end GlobalTheory.ArcPointDescent
