-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.hhFl_muR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:52:39.328082+00:00
-- url     : https://prove2.me/submissions/601d66ad-b6d9-43c3-86e6-033ae242716d

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_f6.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_hhFl_eq
import Theorems.hex_bc.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_hFl_eq
import Theorems.hex_10.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_dimN_eq
import Theorems.hex_59.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_negX_pow_mul
import Theorems.hex_cb.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_map_FA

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
theorem _root_.solution (II : IntersectionSystem) (j : ℕ) :
    hhFl Ψ N II ((muR j : RP Ψ N) ^ (dimX Ψ N j + 1) * fibClass j) =
      -GroundTheory.Heights₂.Heights.LowerBoundFree.hFl Ψ N II (FA Ψ N j ((-1) ^ dimX Ψ N j)) := by
  rw [hhFl_eq, negX_pow_mul, hFl_eq, map_FA, dimN_eq, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring
end GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
