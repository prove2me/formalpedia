-- Prove2me | Definitions.hex_8a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldAbelianTameIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldAbelianTameIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:01:03.494365+00:00
-- url     : https://prove2.me/theorems/8a9d6c02-4f4f-539a-b187-acd0818fb162
-- title:
--   Cm Field Abelian Tame Iff
-- statement:
--   Definitions and structural lemmas for Cm Field Abelian Tame Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmFieldAbelianTameIff.lean

import Mathlib
import Definitions.hex_67.hex_b6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EigenvectorLieDegree
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicDegreeTameRamification
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.HostModel
namespace GlobalTheory.HostRamif
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
end GlobalTheory.HostRamif


