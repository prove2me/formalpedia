-- Prove2me | Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:17:29.266256+00:00
-- url     : https://prove2.me/theorems/e821eb59-4933-59e5-92cd-a3ee3d6ab080
-- title:
--   Exists Haar Split
-- statement:
--   Definitions and structural lemmas for Exists Haar Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
namespace GlobalTheory.SgGlob.LocModel
section Alg
variable {K B : Type} [Field K] [ValuativeRel K] [CommRing B] [Algebra K B]
structure IsUnitGen (cj : B ≃ₐ[K] B) (θ : B) (t n : K) : Prop where
  inj : Function.Injective (algebraMap K B)
  gen : ∀ x : B, ∃ a b : K, x = algebraMap K B a + algebraMap K B b * θ
  tr : θ + cj θ = algebraMap K B t
  nm : θ * cj θ = algebraMap K B n
  t_int : t ∈ 𝒪[K]
  n_int : n ∈ 𝒪[K]
  disc_ne : t ^ 2 - 4 * n ≠ 0
  disc_inv : (t ^ 2 - 4 * n)⁻¹ ∈ 𝒪[K]
namespace IsUnitGen
variable {cj : B ≃ₐ[K] B} {θ : B} {t n : K} (h : IsUnitGen cj θ t n)
include h
end IsUnitGen
end Alg
section Top
variable {K B : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing B] [Algebra K B] [TopologicalSpace B] [IsModuleTopology K B]
end Top
section Build
variable {K B : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing B] [Algebra K B] [TopologicalSpace B] [IsModuleTopology K B]
end Build
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
end GlobalTheory.SgGlob.LocModel


