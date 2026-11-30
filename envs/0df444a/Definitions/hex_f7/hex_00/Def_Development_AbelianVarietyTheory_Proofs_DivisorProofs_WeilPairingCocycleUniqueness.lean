-- Prove2me | Definitions.hex_f7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingCocycleUniqueness
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingCocycleUniqueness
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T23:03:18.921138+00:00
-- url     : https://prove2.me/theorems/f700dbc4-9d51-5fb1-a092-3542fcbdae42
-- title:
--   Weil Pairing Cocycle Uniqueness
-- statement:
--   Definitions and structural lemmas for Weil Pairing Cocycle Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingCocycleUniqueness.lean

import Mathlib
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint
import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev


