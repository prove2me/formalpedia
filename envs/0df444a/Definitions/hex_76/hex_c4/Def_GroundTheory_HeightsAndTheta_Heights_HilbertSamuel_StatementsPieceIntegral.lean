-- Prove2me | Definitions.hex_76.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceIntegral
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceIntegral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:40.544069+00:00
-- url     : https://prove2.me/theorems/76c41c43-9323-5b58-9bb7-f831281eea03
-- title:
--   Statements Piece Integral
-- statement:
--   Definitions and structural lemmas for Statements Piece Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPieceIntegral.lean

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
def PieceIntegral.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ)
    (L : Fin e → HermLine ι) (I : Ideal (MvPolynomial (Σ k, ι k) ℂ)),
    IsArithVar P (e + 1) → (∀ j, IsSmoothHerm (L j)) →
    P.map (MvPolynomial.map (Int.castRingHom ℂ)) ≤ I →
    (∀ z ∈ mcPts P, (∀ f ∈ I, eval z f = 0) →
      ∀ᶠ z' in 𝓝 z, z' ∈ mcPts P → ∀ f ∈ I, eval z' f = 0) →
    ptsIntegral P (pot L) ({z | ∀ f ∈ I, eval z f = 0}.indicator fun _ => (1 : ℝ)) =
      NumbersDVR.intNum ℂ I.radical (fun j => (L j).a)
section Inhabitants
open GroundTheory.Heights₂.Heights.Inter
end Inhabitants
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


