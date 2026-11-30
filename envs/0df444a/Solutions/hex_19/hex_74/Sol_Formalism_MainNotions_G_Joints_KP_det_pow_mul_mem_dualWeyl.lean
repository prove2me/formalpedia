-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.det_pow_mul_mem_dualWeyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:47.249182+00:00
-- url     : https://prove2.me/submissions/8e7f07a8-8f78-41d9-b023-b35fdba3b94d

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
import Theorems.hex_69.hex_c3.Thm_Formalism_MainNotions_G_Joints_KP_det_unit_natPow_eq
import Theorems.hex_b4.hex_60.Thm_Formalism_MainNotions_G_Joints_KP_polynomial_mem_weight_space
import Theorems.hex_ed.hex_98.Thm_Formalism_MainNotions_G_Joints_KP_det_pow_mul_mem_shift
import Theorems.hex_82.hex_64.Thm_Formalism_MainNotions_G_Joints_KP_dualWeylImage_det_shift
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr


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
variable (K : Type) [Field K]
namespace Formalism.MainNotions.G.Joints.KP
theorem _root_.solution (hA : PolyHB) (hB1 : BideterminantInHighestWeight) (hB2 : HBLin) (hB3 : HBMul) (hB4 : HBDet) (hS : Shift)
    (r : ℕ) (c : ℤ) (ka : Fin r → ℤ) (ν : Fin (r + 1) → ℕ) (N : ℤ)
    (h0 : (ν 0 : ℤ) = c + N) (hs : ∀ i : Fin r, (ν i.succ : ℤ) = ka i + N)
    (f : GLCoord K (r + 1)) (hf : f ∈ HB K r c ka) :
    ((detU K (r + 1) ^ N : (GLCoord K (r + 1))ˣ) : GLCoord K (r + 1)) * f ∈ dualWeylImage K (r + 1) ν := by
  obtain ⟨M', P, hP⟩ := IsLocalization.Away.surj (genMat K (r + 1)).det f
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = N + N.natAbs := ⟨(N + N.natAbs).toNat, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = M' + N.natAbs := ⟨_, rfl⟩
  have hg := det_pow_mul_mem_shift K hB3 hB4 r c (ν 0) N ka (fun i => ν i.succ) h0 hs f hf
  have hgM := det_pow_mul_mem_shift K hB3 hB4 r (ν 0) ((fun t => ν t + M) 0 : ℕ) (M : ℤ) (fun i => ν i.succ)
      (fun i => ((fun t => ν t + M) i.succ : ℕ)) (by push_cast; ring) (fun i => by push_cast; ring) _ hg
  have hu : (detU K (r + 1) ^ (M : ℤ) * detU K (r + 1) ^ N : (GLCoord K (r + 1))ˣ) =
      detU K (r + 1) ^ (M' : ℤ) * detU K (r + 1) ^ (e : ℤ) := by
    rw [← zpow_add, ← zpow_add]
    congr 1
    omega
  have hpoly : ((detU K (r + 1) ^ (M : ℤ) : (GLCoord K (r + 1))ˣ) : GLCoord K (r + 1)) *
      (((detU K (r + 1) ^ N : (GLCoord K (r + 1))ˣ) : GLCoord K (r + 1)) * f) =
      io K (r + 1) (P * (genMat K (r + 1)).det ^ e) := by
    rw [← mul_assoc, ← Units.val_mul, hu, Units.val_mul, det_unit_natPow_eq, det_unit_natPow_eq, map_mul, ← hP, map_pow, map_pow]
    ring
  rw [hpoly] at hgM
  have hW := polynomial_mem_weight_space K hA r (fun t => ν t + M) _ hgM
  rw [← hpoly, ← dualWeylImage_det_shift K hA hB1 hB2 hB3 hB4 hS r ν M] at hW
  obtain ⟨y, hy, hyeq⟩ := hW
  have hy2 : y = ((detU K (r + 1) ^ N : (GLCoord K (r + 1))ˣ) : GLCoord K (r + 1)) * f :=
    (Units.mul_right_inj _).1 hyeq
  rwa [← hy2]
end Formalism.MainNotions.G.Joints.KP
