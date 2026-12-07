-- Prove2me | Definitions.hex_52.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationSplitUnitarySchwartzBruhStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationSplitUnitarySchwartzBruhStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:57:01.078797+00:00
-- url     : https://prove2.me/theorems/52789d49-a523-5bd6-8a3b-53c439e7b71b
-- title:
--   Exists Weil Representation Split Unitary Schwartz Bruh Statement
-- statement:
--   Definitions and structural lemmas for Exists Weil Representation Split Unitary Schwartz Bruh Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeilRepresentationSplitUnitarySchwartzBruhStatement.lean

import Mathlib
import Definitions.hex_f3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationSplitUnitarySchwartzBruh
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)


