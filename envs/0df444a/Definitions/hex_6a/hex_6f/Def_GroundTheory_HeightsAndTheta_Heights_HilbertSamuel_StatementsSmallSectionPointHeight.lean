-- Prove2me | Definitions.hex_6a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:58:03.69271+00:00
-- url     : https://prove2.me/theorems/6a6f908f-0c2d-5943-b507-ddcd2c8c6772
-- title:
--   Statements Small Section Point Height
-- statement:
--   Definitions and structural lemmas for Statements Small Section Point Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSmallSectionPointHeight.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
noncomputable section
def SmallSectionPointHeight.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι) (τ : ℕ) (s : Ω) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar (mCoordIdeal y) (D + 1) → Birational y → IsSmoothHerm A →
    1 ≤ τ → s ∈ chartLatNm y A.a τ → s ≠ 0 → IsSmallH (mCoordIdeal y) y A τ s →
    ∃ f : MRing ι, (∃ d, IsMultiHomog f d) ∧ f ∉ mCoordIdeal y ∧
      ∀ W : Ideal (MRing ι), IsArithVar W 1 → mCoordIdeal y ≤ W → f ∉ W → 0 ≤ II K ι W 1 ![A]
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


