-- Prove2me | Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T07:54:01.650783+00:00
-- url     : https://prove2.me/theorems/652616c2-27fe-58f1-949d-465b4d525df0
-- title:
--   Type Norm Of Kummer
-- statement:
--   Definitions and structural lemmas for Type Norm Of Kummer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeNormOfKummer.lean

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors
namespace GlobalTheory.Mem.FieldsEx
variable {E : Type} [Field E] [NumberField E] {h : ℕ}
end GlobalTheory.Mem.FieldsEx
end


