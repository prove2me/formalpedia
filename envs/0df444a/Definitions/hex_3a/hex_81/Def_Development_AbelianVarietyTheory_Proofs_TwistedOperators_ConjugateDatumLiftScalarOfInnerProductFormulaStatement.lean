-- Prove2me | Definitions.hex_3a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateDatumLiftScalarOfInnerProductFormulaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateDatumLiftScalarOfInnerProductFormulaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:06:16.478477+00:00
-- url     : https://prove2.me/theorems/3a819d86-8ba4-5f0b-902f-185aae173c28
-- title:
--   Conjugate Datum Lift Scalar Of Inner Product Formula Statement
-- statement:
--   Definitions and structural lemmas for Conjugate Datum Lift Scalar Of Inner Product Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateDatumLiftScalarOfInnerProductFormulaStatement.lean

import Mathlib
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateDatumLiftScalarOfInnerProductFormula
import Definitions.hex_26.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarAtOf
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


