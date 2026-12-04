-- Prove2me | Definitions.hex_7f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompLinearMapMatrixNonarchLocalField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompLinearMapMatrixNonarchLocalField
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:54:45.951201+00:00
-- url     : https://prove2.me/theorems/7f2a9ac6-92a8-5165-919e-250bb199fe76
-- title:
--   Integral Comp Linear Map Matrix Nonarch Local Field
-- statement:
--   Definitions and structural lemmas for Integral Comp Linear Map Matrix Nonarch Local Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCompLinearMapMatrixNonarchLocalField.lean

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open MeasureTheory
open scoped NNReal Pointwise
namespace GlobalTheory.DetScale
end GlobalTheory.DetScale


