-- Prove2me | Definitions.hex_57.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelBaseChange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T23:25:59.396135+00:00
-- url     : https://prove2.me/theorems/579214dc-91e3-5b27-a90e-b859b35f0902
-- title:
--   Etale Level Base Change
-- statement:
--   Definitions and structural lemmas for Etale Level Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLevelBaseChange.lean

import Mathlib
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLevelPullback
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev


