-- Prove2me | Definitions.hex_44.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryWeilRepresentationIsSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryWeilRepresentationIsSmooth
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-24T22:34:26.167947+00:00
-- url     : https://prove2.me/theorems/4494228c-925b-40b6-9453-93b0d1844889
-- title:
--   Split Unitary Weil Representation Is Smooth
-- statement:
--   Definitions and structural lemmas for Split Unitary Weil Representation Is Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitUnitaryWeilRepresentationIsSmooth.lean

import Mathlib
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_b6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenSubgroupOfSiegelAndOppositeNhdsStatement
import Definitions.hex_fa.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFixedNearOneSiegelParabolicStatement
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
namespace GlobalTheory.KSp
end GlobalTheory.KSp


