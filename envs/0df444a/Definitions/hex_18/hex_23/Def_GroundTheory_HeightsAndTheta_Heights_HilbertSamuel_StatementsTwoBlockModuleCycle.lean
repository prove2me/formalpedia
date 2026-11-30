-- Prove2me | Definitions.hex_18.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockModuleCycle
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockModuleCycle
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:35:10.306847+00:00
-- url     : https://prove2.me/theorems/1823e0a9-433d-5622-85a8-02e54d38f210
-- title:
--   Statements Two Block Module Cycle
-- statement:
--   Definitions and structural lemmas for Statements Two Block Module Cycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsTwoBlockModuleCycle.lean

import Mathlib
import Definitions.hex_08.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
import Definitions.hex_48.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceCycle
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
def TwoBlockModuleCycle.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (x : Ix κ → Ω)
    (B : Matrix (Ix κ) (Ix κ) ℚ) (c : κ) (l : Ix κ → ℤ),
    IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1) → LinearIndependent ℤ x → IsInvMat B →
    Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range (matAct B x)) →
    x ⟨(), c⟩ = ∑ j, (l j : Ω) * matAct B x j →
    ∀ e : Fin D → Fin 2 → ℤ,
      ∑ᶠ W ∈ topComps (twoBlockMInner x (matAct B x) l) D,
          ((multAt (twoBlockMInner x (matAct B x) l) W : ℝ) - multAt (twoBlockMOuter x (matAct B x) c) W) *
            Real.log (charOf W) * (geoNum D W e : ℝ) =
        twoBlockVert x (matAct B x) c l e
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


