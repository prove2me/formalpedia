-- Prove2me | Definitions.hex_a4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntermediateFieldPadicIntegersEqNormLeOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntermediateFieldPadicIntegersEqNormLeOneStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T13:41:49.262364+00:00
-- url     : https://prove2.me/theorems/a4e96fe9-bfe0-5e3a-8d83-04b3c18a6490
-- title:
--   Intermediate Field Padic Integers Eq Norm Le One Statement
-- statement:
--   Definitions and structural lemmas for Intermediate Field Padic Integers Eq Norm Le One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntermediateFieldPadicIntegersEqNormLeOneStatement.lean

import Mathlib
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntermediateFieldPadicIntegersEqNormLeOne
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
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
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory.FrameRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar


