-- Prove2me | Definitions.hex_1e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisTail
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisTail
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T00:54:14.502224+00:00
-- url     : https://prove2.me/theorems/1ec69a7b-725e-5004-877c-ad5522728d47
-- title:
--   Imports Bis Tail
-- statement:
--   Definitions and structural lemmas for Imports Bis Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsBisTail.lean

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
def BlockGenTransfer.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K),
    BlockGen S y k₀ →
    ∀ (Ω' : Type) [Field Ω'] [Algebra S Ω'] (y' : (Σ k, ι k) → Ω'),
      (∀ k, ∃ i, y' ⟨k, i⟩ ≠ 0) → mIdealOver S y ≤ mIdealOver S y' → BlockGen S y' k₀
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


