-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.logVal_clause1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:03:37.954173+00:00
-- url     : https://prove2.me/submissions/cdc7d488-fd67-4b60-859f-fa2f827b1207

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_67.hex_4e.Thm_Formalism_MainNotions_G_Joints_padicGe_sum
import Theorems.hex_d8.hex_c1.Thm_Formalism_MainNotions_G_Joints_padicValNat_lt_of_lt_pow
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (p : ℕ) (hp : p.Prime) (t s : ℕ) :
    PadicGe p (((p ^ (t + 1) : ℕ) : ℚ) ^ s * ∑ y ∈ Finset.Ico 1 (p ^ (t + 1)), ((y : ℚ) ^ s)⁻¹) s := by
  haveI := Fact.mk hp
  rw [Finset.mul_sum]
  apply padicGe_sum
  intro y hy
  rw [Finset.mem_Ico] at hy
  have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
  have hP : ((p ^ (t + 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
  right
  rw [padicValRat.mul (pow_ne_zero _ hP) (inv_ne_zero (pow_ne_zero _ hy0)), padicValRat.inv,
    padicValRat.pow, padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat,
    padicValNat.prime_pow]
  have hv : ((padicValRat p (y : ℚ) : ℤ) : ℝ) ≤ t := by
    rw [padicValRat.of_nat]
    exact_mod_cast padicValNat_lt_of_lt_pow hy.1 hy.2
  push_cast
  nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
end Formalism.MainNotions.G.Joints
