-- Prove2me | Definitions.hex_57.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDiagonalIntegralExtendsLinearFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDiagonalIntegralExtendsLinearFormStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T21:06:39.231886+00:00
-- url     : https://prove2.me/theorems/57af9102-6eb4-5242-aa26-be4131833471
-- title:
--   Lagrangian Diagonal Integral Extends Linear Form Statement
-- statement:
--   Definitions and structural lemmas for Lagrangian Diagonal Integral Extends Linear Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianDiagonalIntegralExtendsLinearFormStatement.lean

import Mathlib
import Definitions.hex_15.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDiagonalIntegralExtendsLinearForm
import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertVacLag GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


