-- Prove2me | Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalStabiliserPointFromUnitaryFixingFrame
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalStabiliserPointFromUnitaryFixingFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:53:53.600696+00:00
-- url     : https://prove2.me/theorems/8c848579-a099-559d-a0bb-138a246e9a2b
-- title:
--   Rational Stabiliser Point From Unitary Fixing Frame
-- statement:
--   Definitions and structural lemmas for Rational Stabiliser Point From Unitary Fixing Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalStabiliserPointFromUnitaryFixingFrame.lean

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
namespace GlobalTheory.GamRat
end GlobalTheory.GamRat


