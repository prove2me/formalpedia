-- Prove2me | Definitions.hex_ba.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsLocRingIntClosure
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsLocRingIntClosure
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:49:39.755796+00:00
-- url     : https://prove2.me/theorems/ba7c67d9-0cee-4a1b-ae14-3b01c3c7d4c0
-- title:
--   Statements Loc Ring Int Closure
-- statement:
--   Definitions and structural lemmas for Statements Loc Ring Int Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StatementsLocRingIntClosure.lean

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
def LocRingIntClosureFinite.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
    (κ : K → K') (v : (Σ k, ι k) → (Σ k', ι' k')) (P' : Ideal (MRing ι')) (n : ℕ) (s : MRing ι) (α : K → ℕ)
    (W : Ideal (MRing ι)) (_hv : IsBlockMap κ v) (hP' : IsArithVar P' (n + 1)),
    IsArithVar (imageZ v P') (n + 1) → IsMultiHomog s α → s ∉ imageZ v P' → W ∈ divSupp (imageZ v P') s →
    haveI := hP'.2.1.1
    letI := ((fracMapZ v P').comp (locRing (imageZ v P') W).subtype).toAlgebra
    letI : Module (locRing (imageZ v P') W) (FractionRing (MRing ι' ⧸ P')) := Algebra.toModule
    ∃ t : Finset (FractionRing (MRing ι' ⧸ P')), ∀ x ∈ semiLocRing P' ∅,
      IsIntegral (locRing (imageZ v P') W) x → x ∈ Submodule.span (locRing (imageZ v P') W) (t : Set _)
end GroundTheory.Heights₂.Heights.Inter


