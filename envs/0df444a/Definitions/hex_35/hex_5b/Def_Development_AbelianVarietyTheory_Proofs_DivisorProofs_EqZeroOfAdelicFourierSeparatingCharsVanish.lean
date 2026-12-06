-- Prove2me | Definitions.hex_35.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAdelicFourierSeparatingCharsVanish
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAdelicFourierSeparatingCharsVanish
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:44:05.946479+00:00
-- url     : https://prove2.me/theorems/355b54bd-c5f3-552b-8edd-945ef77ec39f
-- title:
--   Eq Zero Of Adelic Fourier Separating Chars Vanish
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Adelic Fourier Separating Chars Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAdelicFourierSeparatingCharsVanish.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_ef.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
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
noncomputable section
namespace GlobalTheory.AdelicFourierUniq
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem continuousAdd_AE : ContinuousAdd (AE F E) :=
  IsModuleTopology.toContinuousAdd (AF F) (AE F E)
def homAE : AE F E ≃ₜ (Fin (Module.finrank F E) → AF F) :=
  haveI := continuousAdd_AE F E
  let e := (Algebra.TensorProduct.basis (AF F) (Module.finBasis F E)).equivFun
  { toEquiv := e.toEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
end GlobalTheory.AdelicFourierUniq


