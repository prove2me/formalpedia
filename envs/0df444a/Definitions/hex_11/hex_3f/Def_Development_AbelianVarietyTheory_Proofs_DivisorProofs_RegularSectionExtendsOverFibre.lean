-- Prove2me | Definitions.hex_11.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSectionExtendsOverFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSectionExtendsOverFibre
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:12:31.580646+00:00
-- url     : https://prove2.me/theorems/113fb9b3-4bbc-5e63-99cb-3554e73e367d
-- title:
--   Regular Section Extends Over Fibre
-- statement:
--   Definitions and structural lemmas for Regular Section Extends Over Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularSectionExtendsOverFibre.lean

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_a7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedFibrePointStatement
import Definitions.hex_16.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSectionUnitStalkStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
namespace GlobalTheory.PropZCore
end GlobalTheory.PropZCore


