-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.sizes_bound_of_log_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:14:24.383066+00:00
-- url     : https://prove2.me/submissions/abcef7ef-e161-42c4-83eb-e0056b160e4b

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_62.hex_75.Thm_Formalism_MainNotions_G_Joints_KP_top_right_division_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.G.Joints.KP
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hL : Lift) (hB2 : HBLin) (hB3 : HBMul) (hB4 : HBDet) (hC1 : RedBasic)
    (hC2 : RedHB) (hC3 : RedKer) (hC4 : TopRightDivisionDomain) (hC5 : TopRightCancelConstant) : Formalism.MainNotions.flipOneThree.adm5 D := by
  intro O _ _ _ r c ka f h a hr hf ha hd
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hw
  obtain ⟨f', hf', hd'⟩ := top_right_division_lift hL hB2 hB3 hB4 hC1 hC2 hC3 hC4 hC5 O r c ka hr w hw m f
    (algebraMap O (GLCoord O (r + 1)) (u : O) * h) hf (by
      have e : f - algebraMap O (GLCoord O (r + 1)) (w ^ m) * (algebraMap O (GLCoord O (r + 1)) (u : O) * h) =
          f - algebraMap O (GLCoord O (r + 1)) ((u : O) * w ^ m) * h := by
        rw [map_mul]; ring
      rw [e]; exact hd)
  refine ⟨algebraMap O (GLCoord O (r + 1)) ((u⁻¹ : Oˣ) : O) * f', (hB2 O r c ka).2.2 _ _ hf', ?_⟩
  have e : h - algebraMap O (GLCoord O (r + 1)) ((u⁻¹ : Oˣ) : O) * f' =
      algebraMap O (GLCoord O (r + 1)) ((u⁻¹ : Oˣ) : O) * (algebraMap O (GLCoord O (r + 1)) (u : O) * h - f') := by
    rw [mul_sub, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [e]
  exact Dvd.dvd.mul_left hd' _
end Formalism.MainNotions.G.Joints.KP
