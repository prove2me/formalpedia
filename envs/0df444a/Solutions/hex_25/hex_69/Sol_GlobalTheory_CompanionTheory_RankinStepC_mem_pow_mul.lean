-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinStepC.mem_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:14.983855+00:00
-- url     : https://prove2.me/submissions/5db7b17e-52cd-45a0-90cd-e88d4929c42e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Theorems.hex_32.hex_2d.Thm_GlobalTheory_CompanionTheory_RankinStepC_Pv_pos
import Theorems.hex_0f.hex_64.Thm_GlobalTheory_CompanionTheory_RankinStepC_val_of_ord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinStepC
theorem _root_.solution (n : ℕ) (y : F) :
    (((unifUnit F)⁻¹ ^ n : Fˣ) : F) * y ∈ 𝒪[F] ↔ valuation F y ≤ Pv F ^ n := by
  rw [Valuation.mem_integer_iff, map_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    map_pow, map_inv₀, val_of_ord (ϖ := unifUnit F) ord_unifUnit, inv_pow]
  exact inv_mul_le_one₀ (pow_pos Pv_pos n)
end GlobalTheory.CompanionTheory.RankinStepC
