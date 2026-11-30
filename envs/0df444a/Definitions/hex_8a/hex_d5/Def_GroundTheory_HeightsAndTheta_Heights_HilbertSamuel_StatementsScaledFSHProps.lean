-- Prove2me | Definitions.hex_8a.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSHProps
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSHProps
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:35:45.153649+00:00
-- url     : https://prove2.me/theorems/8ad5d237-4a13-4b79-b985-3c2fcf37067e
-- title:
--   Statements Scaled FSHProps
-- statement:
--   Definitions and structural lemmas for Statements Scaled FSHProps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsScaledFSHProps.lean

import Mathlib
import Definitions.hex_5d.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSTopPos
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
def ScaledFSHProps.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P P0 : Ideal (MRing ι)),
    IsSemipositiveRel P0 P (scaledFSH ι) ∧ IsConjInvariantH (scaledFSH ι) ∧
      MonomialsBounded P (scaledFSH ι) (fun _ => 1)
end GroundTheory.Heights₂.Heights.HilbertSamuel


