-- Prove2me | Definitions.hex_c7.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StFlagMinorsBaseChange
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StFlagMinorsBaseChange
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:12:05.604725+00:00
-- url     : https://prove2.me/theorems/c7817a8a-d09a-4a9f-b1fe-b55d955e94e7
-- title:
--   St Flag Minors Base Change
-- statement:
--   Definitions and structural lemmas for St Flag Minors Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StFlagMinorsBaseChange.lean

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
open MvPolynomial
def FlagMinorsBaseChange.Statement : Prop :=
  ∀ (F : Type) [Field F] (n N1 : ℕ) (B : Matrix (Fin n) (Fin N1) F), LinearIndependent F B →
    Algebra.adjoin F (Set.range fun q : Σ j, PluckerBlocks N1 n j => flagMinor (genMat F n * B.map C) q.1 q.2) =
      Algebra.adjoin F (Set.range fun q : Σ j, PluckerBlocks n n j => flagMinor (genMat F n) q.1 q.2)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter


