-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSNonvanish.smul_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:33:47.377202+00:00
-- url     : https://prove2.me/submissions/07f55c52-e0fe-4e1e-a562-58d2c4e0c6ea

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a7.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalNonvanishing
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSNonvanish
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSNonvanish
theorem _root_.solution {x y : F} {n : ℤ} (hx : x ∈ valBall F 0) (hy : y ∈ valBall F n) :
    x * y ∈ valBall F n := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; exact zero_mem _
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; exact zero_mem _
  rw [mem_valBall_iff_le_ord (mul_ne_zero h0 h1), ord_mul h0 h1]
  rw [mem_valBall_iff_le_ord h0] at hx
  rw [mem_valBall_iff_le_ord h1] at hy
  omega
end GlobalTheory.CompanionTheory.RSNonvanish
