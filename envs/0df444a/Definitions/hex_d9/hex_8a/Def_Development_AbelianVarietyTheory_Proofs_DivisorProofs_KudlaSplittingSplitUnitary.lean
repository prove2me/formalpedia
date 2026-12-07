-- Prove2me | Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KudlaSplittingSplitUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KudlaSplittingSplitUnitary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T03:01:40.028642+00:00
-- url     : https://prove2.me/theorems/d98a6355-5219-5dba-9594-5afe1f318e20
-- title:
--   Kudla Splitting Split Unitary
-- statement:
--   Definitions and structural lemmas for Kudla Splitting Split Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KudlaSplittingSplitUnitary.lean

import Mathlib
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_52.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationSplitUnitarySchwartzBruhStatement
import Definitions.hex_a5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationIntertwinesHeisenbergStatement
import Definitions.hex_89.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesL2SpaceStatement
import Definitions.hex_64.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryWeilRepresentationIsSmoothStatement
import Definitions.hex_55.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharacterAbsScalarBasicPropertiesStatement
import Definitions.hex_ed.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadExtTopologyStatement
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
namespace GlobalTheory
end GlobalTheory


