-- Prove2me | Definitions.hex_65.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitaryStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:44.508695+00:00
-- url     : https://prove2.me/theorems/659d108d-9426-5a4e-8e78-6d56d34436a1
-- title:
--   Local Sobolev Inequality Adelic Unitary Statement
-- statement:
--   Definitions and structural lemmas for Local Sobolev Inequality Adelic Unitary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSobolevInequalityAdelicUnitaryStatement.lean

import Mathlib
import Definitions.hex_d0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitary
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar


