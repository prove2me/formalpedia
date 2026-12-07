-- Prove2me | Definitions.hex_2d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockCoefficientEqConstMulLowestKTypeCoefficientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockCoefficientEqConstMulLowestKTypeCoefficientStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:24:41.009378+00:00
-- url     : https://prove2.me/theorems/2d1fb3c6-bf37-5617-bf60-fc004fdf90bb
-- title:
--   Fock Coefficient Eq Const Mul Lowest KType Coefficient Statement
-- statement:
--   Definitions and structural lemmas for Fock Coefficient Eq Const Mul Lowest KType Coefficient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockCoefficientEqConstMulLowestKTypeCoefficientStatement.lean

import Mathlib
import Definitions.hex_b9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockCoefficientEqConstMulLowestKTypeCoefficient
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_ff.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockCoefficientExtremalEqDiscreteSeries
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues


