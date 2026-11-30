-- Prove2me | solution 1 for GlobalTheory.Sieg.Gal.Rel.zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:58.939856+00:00
-- url     : https://prove2.me/submissions/a86ddab0-b572-4b26-aea7-83d1cca0588c

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_77.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasQExpansionModularForm
import Definitions.hex_28.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitCoeffGaloisLevel
import Theorems.hex_3d.hex_ef.Thm_GlobalTheory_Sieg_Gal_Rel_pow
import Theorems.hex_d0.hex_5e.Thm_GlobalTheory_Sieg_Gal_Rel_inv
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model GlobalTheory.Sieg.Hol PowerSeries
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Gal
local notation "𝕢" => Function.Periodic.qParam
variable {σ : ℂ ≃+* ℂ} {h : ℝ} {f f' g g' : ℍ → ℂ}
namespace GlobalTheory.Sieg.Gal
namespace Rel
theorem _root_.solution (hh : 0 < h) (hf : Rel σ h f f') (hz : ∀ τ, f τ ≠ 0) (hz' : ∀ τ, f' τ ≠ 0) (j : ℤ) :
    Rel σ h (fun τ => f τ ^ j) fun τ => f' τ ^ j := by
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa using hf.pow n
  · simpa using (hf.pow n).inv hh (fun τ => pow_ne_zero _ (hz τ)) fun τ => pow_ne_zero _ (hz' τ)
end Rel
end GlobalTheory.Sieg.Gal
