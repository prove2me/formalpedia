-- Prove2me | Definitions.hex_e3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRegularRepBesselBigCellVectorEqBesselStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRegularRepBesselBigCellVectorEqBesselStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:00:48.640659+00:00
-- url     : https://prove2.me/theorems/e31571d8-a150-5d75-804c-5a5cd2f135c1
-- title:
--   Exists Regular Rep Bessel Big Cell Vector Eq Bessel Statement
-- statement:
--   Definitions and structural lemmas for Exists Regular Rep Bessel Big Cell Vector Eq Bessel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRegularRepBesselBigCellVectorEqBesselStatement.lean

import Mathlib
import Definitions.hex_14.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRegularRepBesselBigCellVectorEqBessel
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


