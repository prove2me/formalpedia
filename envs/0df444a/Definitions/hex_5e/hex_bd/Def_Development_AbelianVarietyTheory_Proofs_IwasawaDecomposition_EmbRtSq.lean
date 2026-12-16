-- Prove2me | Definitions.hex_5e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbRtSq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbRtSq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:47:10.27085+00:00
-- url     : https://prove2.me/theorems/5ebd97b7-d5a4-5154-9efb-d331f3bc667f
-- title:
--   Emb Rt Sq
-- statement:
--   Definitions and structural lemmas for Emb Rt Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EmbRtSq.lean

import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace GlobalTheory.ConjugateMultiplicity
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
end GlobalTheory.ConjugateMultiplicity


