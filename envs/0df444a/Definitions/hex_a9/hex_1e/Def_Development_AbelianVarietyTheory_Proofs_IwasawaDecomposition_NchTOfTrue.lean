-- Prove2me | Definitions.hex_a9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NchTOfTrue
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NchTOfTrue
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T09:40:33.707665+00:00
-- url     : https://prove2.me/theorems/a91e175b-75ea-5ee7-8281-6990d60bf1ba
-- title:
--   Nch TOf True
-- statement:
--   Definitions and structural lemmas for Nch TOf True, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NchTOfTrue.lean

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeightCounting.NchAt
end GlobalTheory.HeightCounting.NchAt


