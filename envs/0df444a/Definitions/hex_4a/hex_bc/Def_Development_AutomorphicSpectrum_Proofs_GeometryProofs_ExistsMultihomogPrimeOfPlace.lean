-- Prove2me | Definitions.hex_4a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsMultihomogPrimeOfPlace
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsMultihomogPrimeOfPlace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T12:13:21.715186+00:00
-- url     : https://prove2.me/theorems/4abc6cb2-3b4a-5dd8-8a70-a7262968b6a3
-- title:
--   Exists Multihomog Prime Of Place
-- statement:
--   Definitions and structural lemmas for Exists Multihomog Prime Of Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsMultihomogPrimeOfPlace.lean

import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Theorems.hex_fa.hex_38.Thm_GroundTheory_FunctionField_Place_valuation_le_one_iff
import Theorems.hex_fe.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_ChartResidueDegree_ratio_23e579f45365

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing GlobalTheory.CompanionTheory.Ar.GeoDeg
namespace GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre
section
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
  {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [IsFunctionField (ZMod p) K]
variable (v : Place (ZMod p) K) (w : (Σ k, J k) → K) (c : ∀ k, J k)
def ratio (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) (hle : ∀ k i, v.valuation (w ⟨k, i⟩) ≤ v.valuation (w ⟨k, c k⟩))
    (q : Σ k, J k) : v.ring :=
  ⟨w q / w ⟨q.1, c q.1⟩, by
    rw [← v.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hle q.1 q.2) zero_le'⟩
variable {v w c}
variable (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) (hle : ∀ k i, v.valuation (w ⟨k, i⟩) ≤ v.valuation (w ⟨k, c k⟩))
end
end GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre


