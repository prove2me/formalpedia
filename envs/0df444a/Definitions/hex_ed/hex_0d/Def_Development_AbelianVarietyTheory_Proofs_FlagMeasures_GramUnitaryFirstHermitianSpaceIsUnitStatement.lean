-- Prove2me | Definitions.hex_ed.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnitaryFirstHermitianSpaceIsUnitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnitaryFirstHermitianSpaceIsUnitStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:17:13.664041+00:00
-- url     : https://prove2.me/theorems/ed0d1a53-5d02-5876-a698-3617fd2b8857
-- title:
--   Gram Unitary First Hermitian Space Is Unit Statement
-- statement:
--   Definitions and structural lemmas for Gram Unitary First Hermitian Space Is Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnitaryFirstHermitianSpaceIsUnitStatement.lean

import Mathlib
import Definitions.hex_50.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnitaryFirstHermitianSpaceIsUnit
import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_f4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryStabiliserOrthogonalSummand
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_a0.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFrameExistence_Transfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


