-- Prove2me | Definitions.hex_79.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteQuotientLatticeEqImageAnisotropicPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteQuotientLatticeEqImageAnisotropicPartStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:06:43.34968+00:00
-- url     : https://prove2.me/theorems/798745e1-2b4a-5a73-b871-41c6e7113d75
-- title:
--   Definite Quotient Lattice Eq Image Anisotropic Part Statement
-- statement:
--   Definitions and structural lemmas for Definite Quotient Lattice Eq Image Anisotropic Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteQuotientLatticeEqImageAnisotropicPartStatement.lean

import Mathlib
import Definitions.hex_d5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteQuotientLatticeEqImageAnisotropicPart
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


