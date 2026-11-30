-- Prove2me | Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:22:48.877224+00:00
-- url     : https://prove2.me/theorems/b51762a9-c479-5455-9c12-9d0f676a2df0
-- title:
--   Statements Two Block Coeff Cycle
-- statement:
--   Definitions and structural lemmas for Statements Two Block Coeff Cycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsTwoBlockCoeffCycle.lean

import Mathlib
import Definitions.hex_38.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockCycle
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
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
def TwoBlockCoeffCycle.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (I : AllFam) (x : Ix κ → Ω)
    (B : Matrix (Ix κ) (Ix κ) ℚ) (m m' : ConeMetric ℂ (Ix κ)) (c : κ) (l : Ix κ → ℤ),
    I.IsFamily → IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1) → LinearIndependent ℤ x → IsInvMat B →
    IsSmoothMetric m → (∀ z, m'.ρ (matActC B z) = m.ρ z) →
    Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range (matAct B x)) →
    x ⟨(), c⟩ = ∑ j, (l j : Ω) * matAct B x j →
    ∀ i ≤ D, twoBlockCoeff I x (matAct B x) m m' D i = twoBlockVert x (matAct B x) c l (twoBlockDegList D i)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


