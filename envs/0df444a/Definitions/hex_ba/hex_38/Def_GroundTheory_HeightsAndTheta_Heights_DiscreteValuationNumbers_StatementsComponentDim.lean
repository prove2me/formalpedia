-- Prove2me | Definitions.hex_ba.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsComponentDim
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsComponentDim
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:32:01.671796+00:00
-- url     : https://prove2.me/theorems/ba3891c4-028e-43f5-8fb7-a94d3ca7ff73
-- title:
--   Statements Component Dim
-- statement:
--   Definitions and structural lemmas for Statements Component Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/StatementsComponentDim.lean

import Mathlib
import Definitions.hex_ab.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
def ComponentDim.Statement : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
    ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
      (P : Ideal (MRing ι O)) (d : ℕ), IsModelOver P d →
      ∀ (a : K → ℕ) (f : MRing ι O), IsMultiHomog f a → f ∉ P →
      ∀ W : Ideal (MRing ι O), divCycle P f W ≠ 0 → (C ϖ : MRing ι O) ∈ W →
        ringKrullDim (MRing ι O ⧸ W) = ((d + Fintype.card K : ℕ) : WithBot ℕ∞)
end
end GroundTheory.Heights₂.Heights.NumbersDVR


