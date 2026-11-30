-- Prove2me | Definitions.hex_96.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockGenFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockGenFinite
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T07:57:34.818813+00:00
-- url     : https://prove2.me/theorems/96c846f5-f3c8-5bef-bc51-d40e05899718
-- title:
--   Statements Block Gen Finite
-- statement:
--   Definitions and structural lemmas for Statements Block Gen Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StatementsBlockGenFinite.lean

import Mathlib
import Definitions.hex_ae.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PullBad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
def BlockGenFinite.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
    (κ : K → K') (v : (Σ k, ι k) → (Σ k', ι' k')) (P' : Ideal (MRing ι')) (n : ℕ),
    IsBlockMap κ v → IsArithVar P' (n + 1) → IsArithVar (imageZ v P') (n + 1) →
    ∃ (f₀ : MRing ι') (a : K' → ℕ), IsMultiHomog f₀ a ∧ f₀ ∉ P' ∧
      ∀ u : (Σ k, ι k) → ℂ, ∃ T : Finset ((Σ k', ι' k') → ℂ),
        ∀ z' ∈ mcPts P', eval z' (map (Int.castRingHom ℂ) f₀) ≠ 0 →
          SameOrbit (fun p => z' (v p)) u → ∃ t ∈ T, SameOrbit z' t
section Inhabitants
open IndefiniteRowSideFullHecke.Inter
end Inhabitants
end GroundTheory.Heights₂.Heights.Inter


