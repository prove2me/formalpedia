-- Prove2me | Definitions.hex_6d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRowAutomorphismsEqLatticeStabilizerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRowAutomorphismsEqLatticeStabilizerStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:06:29.645489+00:00
-- url     : https://prove2.me/theorems/6df1530d-8643-5b18-a4a8-6ed282d71a68
-- title:
--   Card Row Automorphisms Eq Lattice Stabilizer Statement
-- statement:
--   Definitions and structural lemmas for Card Row Automorphisms Eq Lattice Stabilizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardRowAutomorphismsEqLatticeStabilizerStatement.lean

import Mathlib
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRowAutomorphismsEqLatticeStabilizer
import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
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


