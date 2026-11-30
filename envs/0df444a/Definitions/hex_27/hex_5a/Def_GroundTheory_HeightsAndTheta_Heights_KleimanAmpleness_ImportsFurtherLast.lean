-- Prove2me | Definitions.hex_27.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherLast
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherLast
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T00:55:23.980602+00:00
-- url     : https://prove2.me/theorems/275aeabb-5813-517a-b174-21ca5491cb6e
-- title:
--   Imports Further Last
-- statement:
--   Definitions and structural lemmas for Imports Further Last, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsFurtherLast.lean

import Mathlib
import Definitions.hex_5c.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockGenDiagLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
def ModelOfBlockGen.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K),
    (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → BlockGen S y k₀ → IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


