-- Prove2me | Definitions.hex_d6.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocIntegral
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocIntegral
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:46:55.928392+00:00
-- url     : https://prove2.me/theorems/d6b0e97f-afd8-4f16-8ce9-81db66b3bb71
-- title:
--   Statements Semiloc Integral
-- statement:
--   Definitions and structural lemmas for Statements Semiloc Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StatementsSemilocIntegral.lean

import Mathlib
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 IndefiniteRowSideFullHecke.Inter
def SemilocIntegral.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
    (κ : K → K') (v : (Σ k, ι k) → (Σ k', ι' k')) (P' : Ideal (MRing ι')) (n : ℕ) (s : MRing ι) (α : K → ℕ)
    (W : Ideal (MRing ι)) (hv : IsBlockMap κ v) (hP' : IsArithVar P' (n + 1)),
    IsArithVar (imageZ v P') (n + 1) → IsMultiHomog s α → s ∉ imageZ v P' → W ∈ divSupp (imageZ v P') s →
    haveI := hP'.2.1.1
    letI := (locToSemiloc hv P' W).toAlgebra
    Algebra.IsIntegral (locRing (imageZ v P') W) (semiLocRing P' (fibreOver v P' W))
end GroundTheory.Heights₂.Heights.Inter


