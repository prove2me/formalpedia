-- Prove2me | Definitions.hex_87.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedLatticesStableUnderVectorStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedLatticesStableUnderVectorStabilizer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:41.168691+00:00
-- url     : https://prove2.me/theorems/87eec474-f11f-5d13-9bc5-84aa91e83d0b
-- title:
--   Glued Lattices Stable Under Vector Stabilizer
-- statement:
--   Definitions and structural lemmas for Glued Lattices Stable Under Vector Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GluedLatticesStableUnderVectorStabilizer.lean

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbSumFibreEquiv
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryStabilizerSubspaceProd
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowsOrb.StabSet
open GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.RowMean
end GlobalTheory.RowsOrb.StabSet


