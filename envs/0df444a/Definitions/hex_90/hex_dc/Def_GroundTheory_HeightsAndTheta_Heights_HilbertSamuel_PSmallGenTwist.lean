-- Prove2me | Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:13:47.427784+00:00
-- url     : https://prove2.me/theorems/90dc3f35-1ae3-5e3c-89cc-d2fc828fd50c
-- title:
--   PSmall Gen Twist
-- statement:
--   Definitions and structural lemmas for PSmall Gen Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul
noncomputable section
namespace SmallGenTwist
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def SmallGen (y : (Σ k, ι k) → Ω) (A : HermLine ι) : Prop :=
  ∃ (n : ℕ) (w : Fin n → Ω), (∀ j, w j ∈ chartLat y A.a 1) ∧ KH.GeneratesOn y A.a w ∧
    ∀ j, IsSmallH (mCoordIdeal y) y A 1 (w j)
end SmallGenTwist
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


