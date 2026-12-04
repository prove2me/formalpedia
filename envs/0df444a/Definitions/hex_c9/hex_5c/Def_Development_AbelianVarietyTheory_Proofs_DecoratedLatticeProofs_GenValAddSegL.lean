-- Prove2me | Definitions.hex_c9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenValAddSegL
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenValAddSegL
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T20:20:35.895409+00:00
-- url     : https://prove2.me/theorems/c95ceb94-0bdc-5a77-b7ee-56e4cc06e9ec
-- title:
--   Gen Val Add Seg L
-- statement:
--   Definitions and structural lemmas for Gen Val Add Seg L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GenValAddSegL.lean

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_e5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeEsymmScaledMultisetAddSegment
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetIntegral
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Theorems.hex_9b.hex_06.Thm_GlobalTheory_ChainOnto_esymm_add_C
import Theorems.hex_57.hex_b5.Thm_GlobalTheory_ChainOnto_esymm_eq_zero_of_lt
import Theorems.hex_e6.hex_78.Thm_GlobalTheory_ChainOnto_esymm_map_mul_C
import Theorems.hex_bb.hex_9b.Thm_GlobalTheory_ChainOnto_esymm_string
import Theorems.hex_98.hex_86.Thm_GlobalTheory_ChainOnto_natCast_cpow_half
import Theorems.hex_37.hex_d9.Thm_GlobalTheory_ChainOnto_sqrt_sq_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
namespace GlobalTheory.ParHecke.StringEig
open GlobalTheory.ChainOnto (esymm_add_C esymm_map_mul_C esymm_string esymm_eq_zero_of_lt sqrt_sq_C natCast_cpow_half)
end GlobalTheory.ParHecke.StringEig
end


