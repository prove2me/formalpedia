-- Prove2me | solution 1 for P2M_GlobalTheory_GenericFibreExtend_exists_equations__30cadeef183e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:15:27.378318+00:00
-- url     : https://prove2.me/submissions/6aadf2ad-f256-4955-b402-e3bac6fac634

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
import Theorems.hex_c6.hex_34.Thm_GlobalTheory_ExtendLineBundle_unitVal_res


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
namespace GlobalTheory.GenericFibreExtend
theorem _root_.solution (L : LB Y) (hL : L.IsLB) : ∃ f : L.ι → Y.functionFieldˣ,
    ∀ i k, genericPoint Y ∈ L.U i → genericPoint Y ∈ L.U k →
      unitVal _ (L.g i k) = f i / f k := by
  by_cases h : ∃ i₀, genericPoint Y ∈ L.U i₀
  · obtain ⟨i₀, h₀⟩ := h
    refine ⟨fun i => unitVal _ (L.g i i₀), fun i k hi hk => ?_⟩
    have hη : genericPoint Y ∈ L.U i ⊓ L.U k ⊓ L.U i₀ := ⟨⟨hi, hk⟩, h₀⟩
    have e := congrArg (unitVal _) (hL.cocycle i k i₀)
    rw [map_mul, unitVal_res _ hη, unitVal_res _ hη, unitVal_res _ hη] at e
    exact eq_div_iff_mul_eq'.2 e
  · exact ⟨1, fun i _ hi => (h ⟨i, hi⟩).elim⟩
end GlobalTheory.GenericFibreExtend
