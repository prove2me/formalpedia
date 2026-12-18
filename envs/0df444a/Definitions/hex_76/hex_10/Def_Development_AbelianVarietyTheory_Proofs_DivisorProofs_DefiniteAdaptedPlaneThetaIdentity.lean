-- Prove2me | Definitions.hex_76.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteAdaptedPlaneThetaIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteAdaptedPlaneThetaIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T05:44:47.147735+00:00
-- url     : https://prove2.me/theorems/7610d17f-f906-53f8-a80b-45243915fed1
-- title:
--   Definite Adapted Plane Theta Identity
-- statement:
--   Definitions and structural lemmas for Definite Adapted Plane Theta Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteAdaptedPlaneThetaIdentity.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedPlaneVanishing
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolDataAlmostAllPlaces
import Definitions.hex_0f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGLEmbeddingUnitary
import Definitions.hex_d8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupSurjectsGeneralLinearRight
import Definitions.hex_37.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterSmoothUnitaryStatement
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceEmbeddingExistsStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearWittModelLocalStatement
import Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelUnitaryConjugateStatement
import Definitions.hex_43.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelCompactConjugateExistsStatement
import Definitions.hex_e1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelUnitaryIntertwinesStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
noncomputable section
namespace GlobalTheory.ThKLiftGoodSmall
open GlobalTheory.ThKLiftGood GlobalTheory.KSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end GlobalTheory.ThKLiftGoodSmall
end


