-- Prove2me | Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
-- name    : GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:45:53.15203+00:00
-- url     : https://prove2.me/theorems/2955621b-0e18-5d8b-b64d-848cd7acae78
-- title:
--   St Nm Small Into FS
-- statement:
--   Definitions and structural lemmas for St Nm Small Into FS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/StNmSmallIntoFS.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
noncomputable section
def NmSmallIntoFS.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι),
    IsArithVar (mCoordIdeal y) (D + 1) → Birational y → IsSmoothHerm A →
    ∃ (M k : ℕ) (C₀ : ℝ), 1 ≤ M ∧ 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ τ : ℕ,
      ∃ f : {s : chartLatNm y A.a τ // IsSmallH (mCoordIdeal y) y A τ (s : Ω)} →
          {σ : chartLat y (fsScaled ι C).a (M * (τ + k)) //
            IsSmallH (mCoordIdeal y) y (fsScaled ι C) (M * (τ + k)) (σ : Ω)},
        Function.Injective f
end
end GroundTheory.Heights₂.Heights.ForSecondHalf


