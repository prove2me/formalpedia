-- Prove2me | Definitions.hex_02.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResGRangeSpec
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResGRangeSpec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:48:59.819133+00:00
-- url     : https://prove2.me/theorems/024a0119-3e35-5e21-ae1f-10986e1171b0
-- title:
--   Res GRange Spec
-- statement:
--   Definitions and structural lemmas for Res GRange Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResGRangeSpec.lean

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_1d.hex_a4.Thm_GroundTheory_LocalField_CongrData_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.DelGlob.ResRange
variable (Ω K L : Type) [Field Ω] [Field K] [Algebra K Ω] [Field L] [Algebra L Ω] [Algebra K L]
  [IsScalarTower K L Ω]
def embAction : MulAction (G K Ω) (L →ₐ[K] Ω) where
  smul σ φ := (σ : Ω →ₐ[K] Ω).comp φ
  one_smul φ := by ext; rfl
  mul_smul σ τ φ := by ext; rfl
attribute [local instance] embAction
end GlobalTheory.DelGlob.ResRange
namespace GlobalTheory.DelGlob.ResRange
variable (Ω K L : Type) [Field Ω] [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  [Field L] [NumberField L] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]
attribute [local instance] embAction
end GlobalTheory.DelGlob.ResRange
namespace GlobalTheory.DelGlob
end GlobalTheory.DelGlob


