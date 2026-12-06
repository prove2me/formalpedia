-- Prove2me | Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:37:24.657372+00:00
-- url     : https://prove2.me/theorems/68cd6683-8e34-5b21-8493-9fd2faceb2e3
-- title:
--   Continuous Log Hom Is Multiple Of Log Abs
-- statement:
--   Definitions and structural lemmas for Continuous Log Hom Is Multiple Of Log Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLogHomIsMultipleOfLogAbs.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_0b.hex_b2.Def_GroundTheory_GlobalFields_Adele_BaseChange
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
open scoped GroundTheory.Global.AdeleBaseChange NumberField.AdeleRing
noncomputable section
namespace GlobalTheory.IdeleLogHom
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
section Transfer
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def toE : (AE F E)ˣ →* IdeleGroup E :=
  Units.map (adeleTensorAlgEquivLeft F E : AE F E →ₐ[AF F] AdeleRing (𝓞 E) E).toMonoidHom
def ofE : IdeleGroup E →* (AE F E)ˣ :=
  Units.map ((adeleTensorAlgEquivLeft F E).symm : AdeleRing (𝓞 E) E →ₐ[AF F] AE F E).toMonoidHom
end Transfer
section OnE
variable {E : Type} [Field E] [NumberField E]
end OnE
end GlobalTheory.IdeleLogHom


