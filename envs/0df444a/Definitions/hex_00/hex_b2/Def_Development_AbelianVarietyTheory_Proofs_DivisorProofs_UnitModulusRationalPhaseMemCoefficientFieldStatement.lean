-- Prove2me | Definitions.hex_00.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitModulusRationalPhaseMemCoefficientFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitModulusRationalPhaseMemCoefficientFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:26:46.932686+00:00
-- url     : https://prove2.me/theorems/00b2b533-c339-57a3-ba3c-18949880bb6d
-- title:
--   Unit Modulus Rational Phase Mem Coefficient Field Statement
-- statement:
--   Definitions and structural lemmas for Unit Modulus Rational Phase Mem Coefficient Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitModulusRationalPhaseMemCoefficientFieldStatement.lean

import Mathlib
import Definitions.hex_61.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitModulusRationalPhaseMemCoefficientField
import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT Formalism.IndefR.Datum GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.OnCmp
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries GlobalTheory.ConjTwist GlobalTheory.FlatVecSum GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels
open GlobalTheory.BigOn.Exp.SerBase
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar


