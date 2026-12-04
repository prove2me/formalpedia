-- Prove2me | Definitions.hex_35.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueIsLatticeUnimodular
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueIsLatticeUnimodular
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:06:51.645045+00:00
-- url     : https://prove2.me/theorems/3548d43d-b077-587e-830a-cc8c8d8bf3f7
-- title:
--   Glue Is Lattice Unimodular
-- statement:
--   Definitions and structural lemmas for Glue Is Lattice Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlueIsLatticeUnimodular.lean

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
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
namespace GlobalTheory.RowsOrb.Glue
open GlobalTheory.LoopC.RowGlue
end GlobalTheory.RowsOrb.Glue


