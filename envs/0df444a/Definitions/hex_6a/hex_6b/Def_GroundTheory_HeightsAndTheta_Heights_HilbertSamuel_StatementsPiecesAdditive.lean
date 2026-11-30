-- Prove2me | Definitions.hex_6a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPiecesAdditive
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPiecesAdditive
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:34:42.894167+00:00
-- url     : https://prove2.me/theorems/6a6b2851-b8da-58dc-aff7-4c1ef5b646a1
-- title:
--   Statements Pieces Additive
-- statement:
--   Definitions and structural lemmas for Statements Pieces Additive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPiecesAdditive.lean

import Mathlib
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
def PiecesAdditive.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ)
    (L : Fin e → HermLine ι) (J : Type) [Fintype J] (S : J → Set ((Σ k, ι k) → ℂ)) (c : J → ℝ),
    IsArithVar P (e + 1) → (∀ j, IsSmoothHerm (L j)) → (∀ i, IsClosed (S i)) →
    (∀ i (t : K → ℂ) (z : (Σ k, ι k) → ℂ), (∀ k, t k ≠ 0) → z ∈ S i → (fun p => t p.1 * z p) ∈ S i) →
    (∀ z ∈ mcPts P, ∃! i, z ∈ S i) →
    ptsIntegral P (pot L) (fun z => ∑ i, c i * (S i).indicator (fun _ => (1 : ℝ)) z) =
      ∑ i, c i * ptsIntegral P (pot L) ((S i).indicator fun _ => (1 : ℝ))
section Inhabitants
def piecesTest : Bool → Set ((Σ k, PBlk 2 k) → ℂ) := fun b => if b then Set.univ else ∅
end Inhabitants
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


