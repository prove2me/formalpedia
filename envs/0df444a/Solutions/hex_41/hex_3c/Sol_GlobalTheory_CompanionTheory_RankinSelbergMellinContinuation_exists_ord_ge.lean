-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.exists_ord_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:58.913632+00:00
-- url     : https://prove2.me/submissions/947333cb-7e28-4ce7-9dcb-dba7911dfee0

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
import Theorems.hex_12.hex_e8.Thm_GroundTheory_LocalField_modulus_of_ne_zero
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
theorem _root_.solution (B : ℝ) : ∃ M : ℤ, ∀ a : Fˣ, (modulus (a : F) : ℝ) ≤ B → M ≤ ord (a : F) := by
  have hq : (1 : ℝ) < residueCard F := by exact_mod_cast one_lt_residueCard (K := F)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hq
  refine ⟨-(n : ℤ), fun a ha => ?_⟩
  have h1 : (modulus (a : F) : ℝ) = (residueCard F : ℝ) ^ (-ord (a : F)) := by
    rw [modulus_of_ne_zero a.ne_zero, NNReal.coe_zpow, NNReal.coe_natCast]
  have h2 : (residueCard F : ℝ) ^ (-ord (a : F)) < (residueCard F : ℝ) ^ (n : ℤ) := by
    rw [zpow_natCast, ← h1]
    exact ha.trans_lt hn
  have := (zpow_lt_zpow_iff_right₀ hq).1 h2
  omega
end GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
