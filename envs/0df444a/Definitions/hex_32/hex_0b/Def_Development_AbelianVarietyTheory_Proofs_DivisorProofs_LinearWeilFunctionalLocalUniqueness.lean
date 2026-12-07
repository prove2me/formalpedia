-- Prove2me | Definitions.hex_32.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalLocalUniqueness
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalLocalUniqueness
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:54:09.420486+00:00
-- url     : https://prove2.me/theorems/320b34fc-dc93-5f25-a125-261bfd458095
-- title:
--   Linear Weil Functional Local Uniqueness
-- statement:
--   Definitions and structural lemmas for Linear Weil Functional Local Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalLocalUniqueness.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_53.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictFinitePlaceMemSchwartzBruh
import Definitions.hex_38.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMem
import Definitions.hex_c0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFormBox
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedProjectionPreservesSchwartzAdmStatement
import Definitions.hex_8e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartialEvaluationStatement
import Definitions.hex_01.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxProductDiagonalFunctionalNeZeroStatement
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationInvariantFunctionalStatement
import Definitions.hex_50.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterNormOneUnitStatement
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DistribHaarCharSupportedIdeleEqLocalAbsValueStatement
import Definitions.hex_9a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormUnramifiedFactorizationStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_0f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGLEmbeddingUnitary
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LatVac
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.MixedForm
section Abstract
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
end Abstract
section Proj
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
end Proj
section Mixed
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
end Mixed
section Place
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
end Place
section Linear
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
def conjForm {Y : Type} (l : (Y → ℂ) →ₗ[ℂ] ℂ) : (Y → ℂ) →ₗ[ℂ] ℂ where
  toFun f := star (l (star f))
  map_add' f g := by rw [star_add, map_add, star_add]
  map_smul' c f := by rw [star_smul, map_smul, star_smul, star_star]; rfl
end Linear
end GlobalTheory.MixedForm
end


