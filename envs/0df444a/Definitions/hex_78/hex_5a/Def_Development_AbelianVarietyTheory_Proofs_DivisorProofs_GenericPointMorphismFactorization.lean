-- Prove2me | Definitions.hex_78.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointMorphismFactorization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointMorphismFactorization
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:39:29.416904+00:00
-- url     : https://prove2.me/theorems/785ab9e2-5039-524b-935f-5fb367d7cd76
-- title:
--   Generic Point Morphism Factorization
-- statement:
--   Definitions and structural lemmas for Generic Point Morphism Factorization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointMorphismFactorization.lean

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.NormFnField
variable {Z : Scheme.{0}} [IsIntegral Z] {K : Type} [Field K] [Algebra Z.functionField K]
end GlobalTheory.NormFnField
namespace GlobalTheory.NormFnField
end GlobalTheory.NormFnField


