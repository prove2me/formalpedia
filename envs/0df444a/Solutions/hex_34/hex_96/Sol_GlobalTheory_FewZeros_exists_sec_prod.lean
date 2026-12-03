-- Prove2me | solution 1 for GlobalTheory.FewZeros.exists_sec_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:38.954873+00:00
-- url     : https://prove2.me/submissions/9db5bbee-3bee-4b33-af42-861983e9d7c4

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Theorems.hex_c2.hex_9b.Thm_GlobalTheory_BoxSection_mem_nonzeroLocus_prodSec
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FewZeros
namespace GlobalTheory.FewZeros
theorem _root_.solution {X Y : Scheme.{0}} {L : LB X} (hL : L.IsLB) (θ : L.Sec) {K K' : Type} [Fintype K] [Fintype K']
    (φ : K → (Y ⟶ X)) {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ} (h : FormEq φ (fun _ => 1) φ' ε') :
    ∃ s : (LB.LinComb L φ' ε').Sec, ∀ y, y ∈ Out.nonzeroLocus s ↔ ∀ i, φ i y ∈ Out.nonzeroLocus θ := by
  obtain ⟨s, hs⟩ := exists_sec hL h (BoxSection.prodSec L φ fun _ => θ)
  refine ⟨s, fun y => ?_⟩
  choose J hJ using fun χ : Y ⟶ X => exists_chart hL (χ y)
  have hJ' : Good L y J := hJ
  have e : y ∈ Out.nonzeroLocus s ↔ y ∈ Out.nonzeroLocus (BoxSection.prodSec L φ fun _ => θ) :=
    (mem_nonzeroLocus_iff_pull s (𝟙 Y) y (hJ'.mem φ' (𝟙 Y))).trans ((congrArg IsUnit (hs _ (𝟙 Y) y J hJ')).to_iff.trans
      (mem_nonzeroLocus_iff_pull (BoxSection.prodSec L φ fun _ => θ) (𝟙 Y) y (hJ'.mem φ (𝟙 Y))).symm)
  refine e.trans ⟨fun h i => ?_, BoxSection.mem_nonzeroLocus_prodSec L φ _ y⟩
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  have hy : y ∈ LB.wchart L φ l := Y.basicOpen_le _ hl
  have h₁ := (Scheme.mem_basicOpen _ _ y hy).1 hl
  erw [map_prod] at h₁
  have h₂ := (Scheme.mem_basicOpen _ _ y hy).2 (IsUnit.prod_univ_iff.1 h₁ i)
  exact TopologicalSpace.Opens.mem_iSup.2
    ⟨l i, ((Scheme.basicOpen_appLE (φ i) _ _ (LB.wchart_le L φ l i) _).le h₂).2⟩
end GlobalTheory.FewZeros
