-- Prove2me | Definitions.hex_0e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockHorizDiv
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockHorizDiv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:36:09.733277+00:00
-- url     : https://prove2.me/theorems/0eadea9b-cc68-5a07-bfeb-2b01e60f8707
-- title:
--   Statements Two Block Horiz Div
-- statement:
--   Definitions and structural lemmas for Statements Two Block Horiz Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsTwoBlockHorizDiv.lean

import Mathlib
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def TwoBlockHorizDiv.Statement : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (x : Ix κ → Ω) (B : Matrix (Ix κ) (Ix κ) ℚ) (c : κ)
    (l : Ix κ → ℤ),
    Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range (matAct B x)) →
    x ⟨(), c⟩ = ∑ j, (l j : Ω) * matAct B x j →
    ∀ W : Ideal (MRing (FinTwoTypeFamily κ)), IsHorizontal W →
      (W ∈ divSupp (twoBlockIdeal x (matAct B x)) (twoBlockNum l) ↔
          W ∈ divSupp (twoBlockIdeal x (matAct B x)) (twoBlockDen c)) ∧
        (W ∈ divSupp (twoBlockIdeal x (matAct B x)) (twoBlockNum l) →
          multAt (twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockNum l}) W =
            multAt (twoBlockIdeal x (matAct B x) ⊔ Ideal.span {twoBlockDen c}) W)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


