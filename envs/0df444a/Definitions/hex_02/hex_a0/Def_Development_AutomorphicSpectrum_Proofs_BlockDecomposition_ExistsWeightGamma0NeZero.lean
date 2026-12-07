-- Prove2me | Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:23.008066+00:00
-- url     : https://prove2.me/theorems/02a09b66-118c-532d-8f45-7d701f10bb94
-- title:
--   Exists Weight Gamma0 Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Weight Gamma0 Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularGroup CongruenceSubgroup Complex
open scoped MatrixGroups Modular Pointwise ENNReal
namespace GlobalTheory.CompanionTheory.ModularTiling
theorem countableSL : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := by
    unfold Matrix
    infer_instance
  exact Subtype.countable
attribute [local instance] countableSL
variable (Γ : Subgroup SL(2, ℤ))
def tile : Set ℍ := ⋃ x : SL(2, ℤ) ⧸ Γ, {z : ℍ | (Quotient.out x : SL(2, ℤ)) • z ∈ 𝒟}
noncomputable def mult (z : ℍ) : ℝ≥0∞ :=
  ∑' γ : Γ, (tile Γ).indicator (fun _ => (1 : ℝ≥0∞)) ((γ : SL(2, ℤ)) • z)
noncomputable def weight (z : ℍ) : ℝ :=
  (tile Γ).indicator (fun z => 2 / (mult Γ z).toReal) z
variable {Γ}
end GlobalTheory.CompanionTheory.ModularTiling


