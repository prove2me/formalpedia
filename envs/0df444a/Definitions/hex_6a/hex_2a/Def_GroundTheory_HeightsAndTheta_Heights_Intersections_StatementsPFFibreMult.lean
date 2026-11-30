-- Prove2me | Definitions.hex_6a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFFibreMult
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFFibreMult
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:37:33.996206+00:00
-- url     : https://prove2.me/theorems/6a2abe8a-47df-494c-8478-8ee640f4ceb0
-- title:
--   Statements PFFibre Mult
-- statement:
--   Definitions and structural lemmas for Statements PFFibre Mult, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StatementsPFFibreMult.lean

import Mathlib
import Definitions.hex_91.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFFibreSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
def PFFibreMult.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
    (κ : K → K') (v : (Σ k, ι k) → (Σ k', ι' k')) (P' : Ideal (MRing ι')) (d e : ℕ)
    (G : GenFibre v P') (s : MRing ι') (W : Ideal (MRing ι')),
    IsBlockMap κ v → IsArithVar P' e → IsArithVar (imageZ v P') d →
    W ∈ divSupp P' s → IsHorizontal W → imageZ v W = imageZ v P' →
    multAt (fibreIdeal κ G ⊔ Ideal.span {baseSubst κ G s}) (fibreOf κ G W) = multAt (P' ⊔ Ideal.span {s}) W
end
end GroundTheory.Heights₂.Heights.Inter


