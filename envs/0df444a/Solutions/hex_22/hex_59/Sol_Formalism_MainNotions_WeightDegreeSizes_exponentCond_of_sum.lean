-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.exponentCond_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:10:35.519674+00:00
-- url     : https://prove2.me/submissions/e9f9f46b-7825-492a-88e8-bdc6061eec49

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution {L : SizeData₂ D} {X : LocalQuadraticParts.Loc D} {J : ℕ → ℕ → ℕ} {CJ A : ℝ} (hF : FibreLe D) (hT : JTie D X J)
    (hS : JSum D L J CJ A) : admJ D L X CJ A := by
  classical
  refine ⟨fun j w => by rw [hT]; exact Nat.cast_nonneg _, fun j hj T => ?_⟩
  set n := T.sup D.what₂.places.resChar with hn
  refine le_trans ?_ (hS j hj n)
  have hmap : ∀ w ∈ T, D.what₂.places.resChar w ∈ JumpSetsAlt.primesUpTo n := fun w hw => by
    unfold JumpSetsAlt.primesUpTo
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := D.what₂.places.resChar) hw), D.what₂.places.resChar_prime w⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlp : l.Prime := by
    unfold JumpSetsAlt.primesUpTo at hl
    exact (Finset.mem_filter.1 hl).2
  have h1 : ∑ w ∈ T.filter (fun w => D.what₂.places.resChar w = l), SizeData₂.lwP w * ur D w (X.Jx j w) =
      (J j l : ℝ) * ∑ w ∈ T.filter (fun w => D.what₂.places.resChar w = l),
        SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hT, (Finset.mem_filter.1 hw).2]
    unfold ur; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (hF l hlp _ fun w hw => (Finset.mem_filter.1 hw).2) (Nat.cast_nonneg _)
end Formalism.MainNotions.WeightDegreeSizes
