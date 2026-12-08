-- Prove2me | Definitions.hex_54.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorMatrixCoefficientFormulaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorMatrixCoefficientFormulaStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T01:06:14.402841+00:00
-- url     : https://prove2.me/theorems/548759df-a13e-5898-9b49-4cd5a7df7a78
-- title:
--   Fock Vector Matrix Coefficient Formula Statement
-- statement:
--   Definitions and structural lemmas for Fock Vector Matrix Coefficient Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorMatrixCoefficientFormulaStatement.lean

import Mathlib
import Definitions.hex_03.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorMatrixCoefficientFormula
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar


