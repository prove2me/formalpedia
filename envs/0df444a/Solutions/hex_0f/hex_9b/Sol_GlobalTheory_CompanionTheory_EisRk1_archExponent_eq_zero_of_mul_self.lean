-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisRk1.archExponent_eq_zero_of_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:45:12.321484+00:00
-- url     : https://prove2.me/submissions/880ec135-e91d-48ef-96e3-9517c3f8aba6

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_7c.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchExponentEqZeroOfMulSelf
import Theorems.hex_b0.hex_5f.Thm_GroundTheory_Global_archExponent_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1
namespace GlobalTheory.CompanionTheory.EisRk1
theorem _root_.solution {K : Type _} [Field K] [NumberField K]
    (w : InfinitePlace K) {μ : HeckeCharacter K} (hμ : μ * μ = 1) : archExponent w μ = 0 := by
  have h : archExponent w μ = -archExponent w μ := by
    rw [← archExponent_inv, ← eq_inv_of_mul_eq_one_left hμ]
  linarith
end GlobalTheory.CompanionTheory.EisRk1
