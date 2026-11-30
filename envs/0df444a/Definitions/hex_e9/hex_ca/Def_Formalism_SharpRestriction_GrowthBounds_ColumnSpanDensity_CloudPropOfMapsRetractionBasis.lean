-- Prove2me | Definitions.hex_e9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsRetractionBasis
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsRetractionBasis
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:42:00.616353+00:00
-- url     : https://prove2.me/theorems/e9ca0bb0-7560-5fcc-b638-7c4e185b6a91
-- title:
--   Cloud Prop Of Maps Retraction Basis
-- statement:
--   Definitions and structural lemmas for Cloud Prop Of Maps Retraction Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudPropOfMapsRetractionBasis.lean

import Definitions.hex_9b.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudCount
import Definitions.hex_93.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LemmaSMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
def RestCloudMaps : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (mm : ℕ), 1 ≤ mm → ∀ (TT : Finset (Fin n')) (a ccl : ℕ) (aw bw : Fin n' → ℤ)
    (lam0 : Fin n' → Fin (mm + 1 + 1) → ℤ) (A B : TT → ℕ),
    IsBaseWeight TT aw bw ccl lam0 → IsDominant lam0 → (∀ s, s ∉ TT → lam0 s = 0) →
    (∀ s : TT, (A s : ℤ) = aw s - ccl ∧ (B s : ℤ) = bw s - ccl) → 2 * ccl ≤ 8 * a →
    ∀ e : Edge R.W R.Qq (mm + 1 + 1), IsEdge p n' 1 e →
    ∃ (nb : ℕ) (io : Vsp R.Kf (flatW (mm + 1) A B) →ₗ[R.Kf]
        Vsp R.Kf (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl)))
      (U : Fin nb → Vsp R.Kf (flatW (mm + 1) A B) →ₗ[R.Kf] Vsp R.Kf lam0)
      (L : Fin nb → Vsp R.Kf lam0 →ₗ[R.Kf]
        Vsp R.Kf (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl)))
      (ka : Fin nb → ℕ),
      (nb : ℝ) = dimCl TT lam0 ∧ (∀ b, ka b ≤ TT.card * ⌈kappaOneExponent p a (mm + 1)⌉₊) ∧
      (∀ a' b F, L a' (U b F) = if a' = b then ((p : R.Kf) ^ ka b) • io F else 0) ∧
      (∀ F, io F ∈ Re p R.ι R.σ R.w 1 (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl)) e ↔
        F ∈ Re p R.ι R.σ R.w 1 (flatW (mm + 1) A B) e) ∧
      ∀ t c₂ : ℕ, 2 * TT.card * ccl ≤ c₂ →
        (∀ F ∈ CCL R (flatW (mm + 1) A B) t c₂ e,
          io F ∈ CCL R (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl)) t c₂ e) ∧
        (∀ b, ∀ F ∈ CCL R (flatW (mm + 1) A B) t c₂ e, U b F ∈ CCL R lam0 t c₂ e) ∧
        (∀ a', ∀ g ∈ CCL' R (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl)) t c₂ e,
          ((p : R.Kf) ^ (Ar 1 (flatW (mm + 1) (fun s => A s + 2 * ccl) (fun s => B s + 2 * ccl)) - Ar 1 lam0)) •
            (g ∘ₗ L a') ∈ CCL' R lam0 t (c₂ - 2 * TT.card * ccl) e)
end Formalism.MainNotions.flipOneThree.Pf
end


