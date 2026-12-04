-- Prove2me | Definitions.hex_b5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryFixingActsOnComplementFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryFixingActsOnComplementFrameStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:25:18.542425+00:00
-- url     : https://prove2.me/theorems/b5001aba-93ef-54bd-adad-b9c66e92e84a
-- title:
--   Rational Unitary Fixing Acts On Complement Frame Statement
-- statement:
--   Definitions and structural lemmas for Rational Unitary Fixing Acts On Complement Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalUnitaryFixingActsOnComplementFrameStatement.lean

import Mathlib
import Definitions.hex_5c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryFixingActsOnComplementFrame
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


