-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.T1.lat_charpoly_lmul_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:15:25.116393+00:00
-- url     : https://prove2.me/submissions/aa613dda-b655-4509-bafb-d3985399d8d6

import Mathlib
import Definitions.hex_49.hex_83.Def_ReciprocityTheory_ReductiveGroups_Lattices_LatUnrCharA
import Theorems.hex_8c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_T1_lat_charpoly_blockDiagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.T1
open NumberField IsDedekindDomain Polynomial
namespace ReciprocityTheory.ChartRestriction.T1
theorem _root_.solution {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F] (x : F) :
    LinearMap.charpoly (Algebra.lmul K F x) = (minpoly K x) ^ Module.finrank (IntermediateField.adjoin K {x}) F := by
  classical
  have hx : IsIntegral K x := IsIntegral.of_finite K x
  let pb := IntermediateField.adjoin.powerBasis hx
  let c := Module.finBasis (IntermediateField.adjoin K {x}) F
  have hgen : algebraMap (IntermediateField.adjoin K {x}) F pb.gen = x := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  have key := Algebra.smulTower_leftMulMatrix_algebraMap pb.basis c pb.gen
  rw [hgen] at key
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul K F x) (pb.basis.smulTower c),
    ← Algebra.leftMulMatrix_apply, key]
  rw [lat_charpoly_blockDiagonal, Finset.prod_const, Finset.card_univ, charpoly_leftMulMatrix,
    IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, Fintype.card_fin]
end ReciprocityTheory.ChartRestriction.T1
