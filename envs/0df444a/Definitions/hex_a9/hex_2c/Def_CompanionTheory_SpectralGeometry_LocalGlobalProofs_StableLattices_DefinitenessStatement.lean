-- Prove2me | Definitions.hex_a9.hex_2c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DefinitenessStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DefinitenessStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:41:12.861131+00:00
-- url     : https://prove2.me/theorems/a92c520c-2d41-5fed-916b-0fa4a265b5d1
-- title:
--   Definiteness Statement
-- statement:
--   Definitions and structural lemmas for Definiteness Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DefinitenessStatement.lean

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_5c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalUnitaryGroupIsoConjIsometry
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_b9.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedField
import Definitions.hex_b8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfValuedSubOneLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter Matrix
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.DefiniteForm
open CompanionTheory.Rg.Fl
section Forms
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
end Forms
section Tensor
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (R : Type) [CommRing R] [Algebra F R]
end Tensor
end GlobalTheory.CompanionTheory.DefiniteForm
end


