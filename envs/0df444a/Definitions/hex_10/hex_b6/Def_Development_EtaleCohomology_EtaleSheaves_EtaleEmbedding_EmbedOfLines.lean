-- Prove2me | Definitions.hex_10.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEmbedding_EmbedOfLines
-- name    : Development_EtaleCohomology_EtaleSheaves_EtaleEmbedding_EmbedOfLines
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:12.987427+00:00
-- url     : https://prove2.me/theorems/10b6d124-6617-40fa-bb09-f9a97c48e700
-- title:
--   Embed Of Lines
-- statement:
--   Definitions and structural lemmas for Embed Of Lines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleEmbedding/EmbedOfLines.lean

import Definitions.hex_97.hex_05.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
namespace LateralTheory.E.EmbedPf
def LineChart : Prop := ∀ {L S : Scheme.{0}} (l : L ⟶ S), IsLine l → ∀ (R : Type) [CommRing R]
  (j0 : Spec (CommRingCat.of R) ⟶ S), IsOpenImmersion j0 →
    ∃ j : Spec (CommRingCat.of (Polynomial R)) ⟶ L, IsOpenImmersion j ∧
      j ≫ l = Spec.map (CommRingCat.ofHom Polynomial.C) ≫ j0
end LateralTheory.E.EmbedPf


