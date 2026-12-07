-- Prove2me | Definitions.hex_6e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDeterminantOpenImage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDeterminantOpenImage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:14.687629+00:00
-- url     : https://prove2.me/theorems/6e29b9ab-7258-5cc1-b8a4-2ac63d3b6427
-- title:
--   Unitary Determinant Open Image
-- statement:
--   Definitions and structural lemmas for Unitary Determinant Open Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDeterminantOpenImage.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_d8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupSurjectsGeneralLinearRight
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun MeasureTheory Topology
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.SkewLeviNear
open GlobalTheory.EmbChart GlobalTheory.LeviAtPlace GlobalTheory.SkewLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
end GlobalTheory.SkewLeviNear
namespace GlobalTheory.SkewLeviNear
open GlobalTheory.EmbChart GlobalTheory.LeviAtPlace GlobalTheory.SkewLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
end GlobalTheory.SkewLeviNear
namespace GlobalTheory.SkewLeviNear
open GlobalTheory.EmbChart GlobalTheory.LeviAtPlace GlobalTheory.SkewLevi
end GlobalTheory.SkewLeviNear


