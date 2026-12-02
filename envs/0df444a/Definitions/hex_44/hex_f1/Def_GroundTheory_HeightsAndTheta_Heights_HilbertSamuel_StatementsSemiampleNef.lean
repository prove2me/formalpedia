-- Prove2me | Definitions.hex_44.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T16:03:00.215497+00:00
-- url     : https://prove2.me/theorems/44f17d7c-eb83-5c00-b111-e90769196945
-- title:
--   Statements Semiample Nef
-- statement:
--   Definitions and structural lemmas for Statements Semiample Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSemiampleNef.lean

import Mathlib
import Definitions.hex_50.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_Dominated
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def SemiampleNef.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (a : K → ℤ),
    IndefiniteRowSideFullHecke.HilbertSamuel.IsSemiampleOnFibres P a → NefOnFibres P a
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


