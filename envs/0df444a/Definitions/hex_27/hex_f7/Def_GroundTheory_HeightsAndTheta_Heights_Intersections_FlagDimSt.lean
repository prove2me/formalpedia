-- Prove2me | Definitions.hex_27.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FlagDimSt
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_FlagDimSt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:18:09.331747+00:00
-- url     : https://prove2.me/theorems/27f7a127-4314-4808-9e44-fac747aafc00
-- title:
--   Flag Dim St
-- statement:
--   Definitions and structural lemmas for Flag Dim St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/FlagDimSt.lean

import Mathlib
import Definitions.hex_74.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjLineRankTwoPushforwardHypotheses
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
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
def flagIdealOver (F : Type) [Field F] (n : ℕ) : Ideal (MRingOver F (PluckerBlocks n n)) :=
  RingHom.ker (aeval (fun q : Σ j, PluckerBlocks n n j => flagMinor (genMat F n) q.1 q.2) :
    MRingOver F (PluckerBlocks n n) →ₐ[F] MvPolynomial (Fin n × Fin n) F)
def FlagDim.Statement : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ), IsProjVarF (flagIdealOver F n) (flagDim n)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter


