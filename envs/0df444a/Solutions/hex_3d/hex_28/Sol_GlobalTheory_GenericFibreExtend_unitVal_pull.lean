-- Prove2me | solution 1 for GlobalTheory.GenericFibreExtend.unitVal_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:29:13.716686+00:00
-- url     : https://prove2.me/submissions/a5c305f1-3246-472c-8910-f99f3d3d408c

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_7d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRigidifiedExtensionOfGenericFibre
import Theorems.hex_a1.hex_60.Thm_GlobalTheory_GenericFibreExtend_unitVal_pullU
import Theorems.hex_c6.hex_34.Thm_GlobalTheory_ExtendLineBundle_unitVal_res
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ExtendLineBundle
noncomputable section
open GlobalTheory GlobalTheory.GenericFibreExtend
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
variable (j : Y ⟶ X) (hη : j (genericPoint Y) ⤳ genericPoint X)
namespace GlobalTheory.GenericFibreExtend
theorem _root_.solution (M : LB X) (p q : PUnit → M.ι)
    (h : genericPoint Y ∈ (LB.wchart M (fun _ => j) p ⊓ LB.wchart M (fun _ => j) q)) :
    unitVal _ ((M.pull j).g p q) = unitMap j hη (unitVal _ (M.g (p ⟨⟩) (q ⟨⟩))) := by
  have hle : LB.wchart M (fun _ => j) p ⊓ LB.wchart M (fun _ => j) q ≤
      j ⁻¹ᵁ (M.U (p ⟨⟩) ⊓ M.U (q ⟨⟩)) := fun y hy =>
    ⟨LB.wchart_le M (fun _ => j) p ⟨⟩ hy.1, LB.wchart_le M (fun _ => j) q ⟨⟩ hy.2⟩
  have e : (M.pull j).g p q = res hle (pullU j _ (M.g (p ⟨⟩) (q ⟨⟩))) := by
    change (∏ _k : PUnit.{1}, (res hle (pullU j _ (M.g (p _k) (q _k)))) ^ (1 : ℤ)) = _
    rw [Fintype.prod_unique, zpow_one]
  rw [e]
  refine (unitVal_res _ h _).trans (unitVal_pullU j hη ?_ _)
  exact ⟨LB.wchart_le M (fun _ => j) p ⟨⟩ h.1, LB.wchart_le M (fun _ => j) q ⟨⟩ h.2⟩
end GlobalTheory.GenericFibreExtend
