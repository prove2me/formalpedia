-- Prove2me | Definitions.hex_87.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalTotallyPositiveDefiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalTotallyPositiveDefiniteStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:42:46.857391+00:00
-- url     : https://prove2.me/theorems/87f4ea0c-4cda-5da8-99eb-29f24ceb25f5
-- title:
--   Anisotropic Orthogonal Totally Positive Definite Statement
-- statement:
--   Definitions and structural lemmas for Anisotropic Orthogonal Totally Positive Definite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicOrthogonalTotallyPositiveDefiniteStatement.lean

import Mathlib
import Definitions.hex_25.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalTotallyPositiveDefinite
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


