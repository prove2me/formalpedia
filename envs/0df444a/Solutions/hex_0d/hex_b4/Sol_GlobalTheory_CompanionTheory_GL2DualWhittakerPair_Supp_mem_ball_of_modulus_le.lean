-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.mem_ball_of_modulus_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:45:24.709318+00:00
-- url     : https://prove2.me/submissions/95640339-838b-4823-bc83-8666e06e8d6d

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBounded
import Theorems.hex_12.hex_e8.Thm_GroundTheory_LocalField_modulus_of_ne_zero
import Theorems.hex_61.hex_d1.Thm_GroundTheory_LocalField_one_lt_residueCard_nnreal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp
theorem _root_.solution (n : ℤ) {t : F} (ht : modulus t ≤ (residueCard F : NNReal) ^ (-n)) :
    t ∈ valBall F n := by
  by_cases t0 : t = 0
  · rw [t0]; exact zero_mem _
  rw [mem_valBall_iff_le_ord t0]
  rw [modulus_of_ne_zero t0] at ht
  have := (zpow_le_zpow_iff_right₀ one_lt_residueCard_nnreal).1 ht
  omega
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp
