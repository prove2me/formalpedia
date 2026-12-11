-- Prove2me | Definitions.hex_7f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPhiOfFrameInjectiveShiftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPhiOfFrameInjectiveShiftStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T21:33:27.306485+00:00
-- url     : https://prove2.me/theorems/7fdd0576-8d69-5501-825b-020a0f02d712
-- title:
--   Is Phi Of Frame Injective Shift Statement
-- statement:
--   Definitions and structural lemmas for Is Phi Of Frame Injective Shift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPhiOfFrameInjectiveShiftStatement.lean

import Mathlib
import Definitions.hex_b7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPhiOfFrameInjectiveShift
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


