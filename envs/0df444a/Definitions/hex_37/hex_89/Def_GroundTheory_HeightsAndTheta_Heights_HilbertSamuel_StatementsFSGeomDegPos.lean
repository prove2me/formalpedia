-- Prove2me | Definitions.hex_37.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFSGeomDegPos
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFSGeomDegPos
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:33:11.57723+00:00
-- url     : https://prove2.me/theorems/3789ee56-9b84-5600-a5f9-61d013023a31
-- title:
--   Statements FSGeom Deg Pos
-- statement:
--   Definitions and structural lemmas for Statements FSGeom Deg Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsFSGeomDegPos.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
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
open ReciprocityTheory.ChartRestriction.G.Geo
def FSGeomDegPos.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ),
    IsArithVar P (e + 1) → 0 < ptsIntegral P (pot fun _ : Fin e => fsH ι) (fun _ => 1)
end GroundTheory.Heights₂.Heights.HilbertSamuel


