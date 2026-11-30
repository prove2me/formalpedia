-- Prove2me | Definitions.hex_7c.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFFibreBij
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFFibreBij
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:37:08.474981+00:00
-- url     : https://prove2.me/theorems/7ca0a4d1-43be-48a5-8349-c1fcd85f096a
-- title:
--   Statements PFFibre Bij
-- statement:
--   Definitions and structural lemmas for Statements PFFibre Bij, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StatementsPFFibreBij.lean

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
def PFFibreBij.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
    (κ : K → K') (v : (Σ k, ι k) → (Σ k', ι' k')) (P' : Ideal (MRing ι')) (d e : ℕ)
    (G : GenFibre v P') (s : MRing ι'),
    IsBlockMap κ v → IsArithVar P' e → IsArithVar (imageZ v P') d →
    Set.BijOn (fibreOf κ G) {W | W ∈ divSupp P' s ∧ IsHorizontal W ∧ imageZ v W = imageZ v P'}
      (divSupp (fibreIdeal κ G) (baseSubst κ G s))
end
end GroundTheory.Heights₂.Heights.Inter


