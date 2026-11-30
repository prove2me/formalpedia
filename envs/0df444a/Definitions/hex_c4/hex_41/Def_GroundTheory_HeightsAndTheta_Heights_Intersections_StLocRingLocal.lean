-- Prove2me | Definitions.hex_c4.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StLocRingLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StLocRingLocal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:49:08.102795+00:00
-- url     : https://prove2.me/theorems/c441cd24-4bc3-432f-993c-86429089f621
-- title:
--   St Loc Ring Local
-- statement:
--   Definitions and structural lemmas for St Loc Ring Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StLocRingLocal.lean

import Mathlib
import Definitions.hex_1f.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LocRing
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
def LocRingLocal.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P W : Ideal (MRing ι)),
    P.IsPrime → W.IsPrime → P ≤ W →
    IsLocalRing (locRing P W) ∧
      ∀ (y : locRing P W) (u v : MRing ι) (a : K → ℕ), IsMultiHomog u a → IsMultiHomog v a → v ∉ W →
        (y : FractionRing (MRing ι ⧸ P)) * algebraMap (MRing ι ⧸ P) (FractionRing (MRing ι ⧸ P)) (Ideal.Quotient.mk P v) = algebraMap (MRing ι ⧸ P) (FractionRing (MRing ι ⧸ P)) (Ideal.Quotient.mk P u) →
        (IsUnit y ↔ u ∉ W)
end
end GroundTheory.Heights₂.Heights.Inter


