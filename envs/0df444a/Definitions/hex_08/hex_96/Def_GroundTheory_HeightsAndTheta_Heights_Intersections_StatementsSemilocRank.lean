-- Prove2me | Definitions.hex_08.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRank
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRank
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:28:54.751411+00:00
-- url     : https://prove2.me/theorems/08960b8f-a648-4018-953f-40c51ad04249
-- title:
--   Statements Semiloc Rank
-- statement:
--   Definitions and structural lemmas for Statements Semiloc Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StatementsSemilocRank.lean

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
def SemilocRank.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
    (κ : K → K') (v : (Σ k, ι k) → (Σ k', ι' k')) (P' : Ideal (MRing ι')) (n : ℕ)
    (G : GenFibre v P') (J : IFamily G.Φ (fibreIdx ι' κ)) (s : MRing ι) (α : K → ℕ)
    (W : Ideal (MRing ι)) (hv : IsBlockMap κ v) (hP' : IsArithVar P' (n + 1)),
    IsArithVar (imageZ v P') (n + 1) → IsFieldIntersection J → IsMultiHomog s α → s ∉ imageZ v P' →
    W ∈ divSupp (imageZ v P') s →
    haveI := hP'.2.1.1
    letI := (locToSemiloc hv P' W).toAlgebra
    (Module.finrank (locRing (imageZ v P') W) (semiLocRing P' (fibreOver v P' W)) : ℤ) =
      J (fibreIdeal κ G) 0 Fin.elim0
end GroundTheory.Heights₂.Heights.Inter


