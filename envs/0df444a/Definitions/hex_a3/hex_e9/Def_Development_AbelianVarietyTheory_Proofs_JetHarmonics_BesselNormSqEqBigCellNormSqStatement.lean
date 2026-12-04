-- Prove2me | Definitions.hex_a3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSqStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:46:12.878228+00:00
-- url     : https://prove2.me/theorems/a3e985b8-f262-5a3a-a6e1-49163f60f2f2
-- title:
--   Bessel Norm Sq Eq Big Cell Norm Sq Statement
-- statement:
--   Definitions and structural lemmas for Bessel Norm Sq Eq Big Cell Norm Sq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselNormSqEqBigCellNormSqStatement.lean

import Mathlib
import Definitions.hex_d4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSq
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


