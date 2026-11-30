-- Prove2me | Definitions.hex_eb.hex_de.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKOrb
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzKOrb
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T17:55:40.102183+00:00
-- url     : https://prove2.me/theorems/ebde11fa-5323-5ded-a3ba-fcee27031bec
-- title:
--   Dz KOrb
-- statement:
--   Definitions and structural lemmas for Dz KOrb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKOrb.lean

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.Published
noncomputable section
namespace DiscreteGroups.sglob.DzType.Kon
def fo (g n : ℕ) {K : Type} [Field K] (θ : Kˣ →* ℂˣ) (z : Kˣ) : ℂ :=
  ∑ i ∈ Finset.range n, ((θ (z ^ g ^ i) : ℂˣ) : ℂ)
section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
end
end DiscreteGroups.sglob.DzType.Kon


