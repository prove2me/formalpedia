-- Prove2me | Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:32:15.844591+00:00
-- url     : https://prove2.me/theorems/ac803421-e6fa-5b2f-a12a-c8a04c39884b
-- title:
--   Statements Lift Model Nef
-- statement:
--   Definitions and structural lemmas for Statements Lift Model Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsLiftModelNef.lean

import Mathlib
import Definitions.hex_fb.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalNef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
def LiftModelNef.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
    (Ω : Type) [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (α : K → ℤ) (b a₀ : ℕ) (I : IFamily ℚ ι),
    IsFieldIntersection I → IsArithVar (mCoordIdeal y) (D + 1) → Birational y → KH.NefOnF I (KH.genIdeal y) α →
    1 ≤ b → 1 ≤ a₀ →
    (∀ ℓ : ℕ, ℓ.Prime → KH.AmpleV (ZMod ℓ) (fibreIdeal ℓ y) (b • α + fun _ => (a₀ : ℤ))) →
    ∃ (a : ℕ) (ι' : Type) (_ : Fintype ι') (x' : ι' → Ω),
      1 ≤ a ∧ (∀ j, x' j ∈ chartLat y (a • (b • α + fun _ => (a₀ : ℤ))) 1) ∧
        KH.GeneratesOn y (a • (b • α + fun _ => (a₀ : ℤ))) x' ∧ Birational (fun p : Σ _ : Unit, ι' => x' p.2)
end GroundTheory.Heights₂.Heights.HilbertSamuel


