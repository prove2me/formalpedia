-- Prove2me | Definitions.hex_d2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumRepsDatumEq
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumRepsDatumEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:03:16.977366+00:00
-- url     : https://prove2.me/theorems/d263a3ac-0b5c-5b4c-beaf-35d3fc35778c
-- title:
--   Sum Reps Datum Eq
-- statement:
--   Definitions and structural lemmas for Sum Reps Datum Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumRepsDatumEq.lean

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_86.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricHeckeSumTermAtCosetStatement
import Definitions.hex_36.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterParahoricCosetsEqSchurCountStatement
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
open Classical
namespace GlobalTheory.ParHeckeTarget
end GlobalTheory.ParHeckeTarget


