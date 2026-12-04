-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.hhFl_test
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:27:15.843966+00:00
-- url     : https://prove2.me/submissions/8b926466-058b-43dc-a7e8-b60b65975a8a

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_25.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_muSmall_of_le
import Theorems.hex_bd.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_muR_sub_muSmall
import Theorems.hex_a3.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_muR_homog
import Theorems.hex_88.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_muSmall_homog
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
open GroundTheory.Heights₂.Heights.LowerBoundFree (FA Jint fib dimN)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
theorem _root_.solution (II : IntersectionSystem) {j d : ℕ}
    (hkill : ∀ τ (Q : RP Ψ N), Q.IsHomogeneous (dimFl Ψ N) → hhFl Ψ N II (pk τ 1 * Q) = 0)
    (hf : (fibClass j : RP Ψ N).IsHomogeneous d) (hd : dimX Ψ N j + d = dimFl Ψ N) :
    hhFl Ψ N II (testPoly j) = hhFl Ψ N II ((muR j : RP Ψ N) ^ (dimX Ψ N j + 1) * fibClass j) := by
  rw [testPoly]
  by_cases h : N - j ≤ j
  · rw [muSmall_of_le h]
  · have e := geom_sum₂_mul (muR j : RP Ψ N) (muSmall j) (dimX Ψ N j + 1)
    rw [muR_sub_muSmall h] at e
    set Q : RP Ψ N := (∑ i ∈ Finset.range (dimX Ψ N j + 1),
      (muR j : RP Ψ N) ^ i * muSmall j ^ (dimX Ψ N j + 1 - 1 - i)) * fibClass j with hQ
    have e2 : (muR j : RP Ψ N) ^ (dimX Ψ N j + 1) * fibClass j =
        muSmall j ^ (dimX Ψ N j + 1) * fibClass j + sAll * Q := by
      rw [hQ, ← mul_assoc, mul_comm sAll, e]
      ring
    have hQh : Q.IsHomogeneous (dimFl Ψ N) := by
      rw [← hd, hQ]
      refine IsHomogeneous.mul ?_ hf
      refine IsHomogeneous.sum _ _ _ fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have := ((muR_homog (Ψ := Ψ) (N := N) j).pow i).mul ((muSmall_homog (Ψ := Ψ) (N := N) j).pow (dimX Ψ N j + 1 - 1 - i))
      have e3 : 1 * i + 1 * (dimX Ψ N j + 1 - 1 - i) = dimX Ψ N j := by omega
      rwa [e3] at this
    rw [e2, map_add, sAll, Finset.sum_mul, map_sum, Finset.sum_eq_zero fun τ _ => hkill τ Q hQh, add_zero]
end GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
