-- Prove2me | Definitions.hex_8f.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StTensor
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StTensor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T17:53:25.05431+00:00
-- url     : https://prove2.me/theorems/8f4929b8-184d-5d59-a259-367cd6e9b225
-- title:
--   St Tensor
-- statement:
--   Definitions and structural lemmas for St Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/StTensor.lean

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Definitions.hex_77.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrreducibleSmoothAdmissibleStatement
import Definitions.hex_f2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyExistsDoubleCosetAntiInvolutionUnitaryStatement
import Definitions.hex_2e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandPairSphericalVectorUniqueStatement
import Definitions.hex_27.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryClosureLocalComponentsOpen
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.AutMult CompanionTheory.Rg.Fl
open GlobalTheory.PRep (IsAdmissible fixed)
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.RestT
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
def plK (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) :
    ∀ u : Formalism.MainNotions.SchurIrreducible.Pl F, Subgroup (GPl σ J u)
  | .inl _ => ⊥
  | .inr v => stabLoc σ J L v
end Adelic
end GlobalTheory.CompanionTheory.RestT
end


