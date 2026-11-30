-- Prove2me | Definitions.hex_28.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitCoeffGaloisLevel
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitCoeffGaloisLevel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:36:54.87431+00:00
-- url     : https://prove2.me/theorems/2869ac74-f1fd-4142-8b36-9fc27402b994
-- title:
--   Smoothed Siegel Unit Coeff Galois Level
-- statement:
--   Definitions and structural lemmas for Smoothed Siegel Unit Coeff Galois Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitCoeffGaloisLevel.lean

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_77.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasQExpansionModularForm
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
namespace GlobalTheory.Sieg.Gal
local notation "𝕢" => Function.Periodic.qParam
variable {σ : ℂ ≃+* ℂ} {h : ℝ} {f f' g g' : ℍ → ℂ}
def Cj (σ : ℂ ≃+* ℂ) (h : ℝ) (f f' : ℍ → ℂ) : Prop :=
  ∃ φ, HasQExpansion h f φ ∧ HasQExpansion h f' (PowerSeries.map (σ : ℂ →+* ℂ) φ)
def Rel (σ : ℂ ≃+* ℂ) (h : ℝ) (f f' : ℍ → ℂ) : Prop :=
  ∃ k : ℕ, Cj σ h (fun τ => 𝕢 h τ ^ k * f τ) fun τ => 𝕢 h τ ^ k * f' τ
end GlobalTheory.Sieg.Gal
namespace GlobalTheory.Sieg
open Gal
end GlobalTheory.Sieg


