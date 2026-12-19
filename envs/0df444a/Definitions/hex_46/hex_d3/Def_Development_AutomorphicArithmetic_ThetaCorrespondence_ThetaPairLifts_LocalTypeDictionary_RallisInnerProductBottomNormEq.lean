-- Prove2me | Definitions.hex_46.hex_d3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_RallisInnerProductBottomNormEq
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_RallisInnerProductBottomNormEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T07:10:53.053369+00:00
-- url     : https://prove2.me/theorems/46d33c56-c05d-5da6-8e35-b1e7cfb88255
-- title:
--   Rallis Inner Product Bottom Norm Eq
-- statement:
--   Definitions and structural lemmas for Rallis Inner Product Bottom Norm Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/RallisInnerProductBottomNormEq.lean

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_dd.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeFormAnisoOfGlobalEuler
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_3c.hex_69.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaTowerCompatibility
import Definitions.hex_c2.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_SiegelWeilFockAnisotropicUnconditional
import Definitions.hex_8f.hex_05.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_FockAnisoFree
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
namespace GlobalTheory.BottomRallis
variable {D : D7}
end GlobalTheory.BottomRallis
namespace GlobalTheory.BottomRallis
variable {D : D7}
end GlobalTheory.BottomRallis
namespace GlobalTheory.BottomRallis
variable {D : D7}
end GlobalTheory.BottomRallis
namespace GlobalTheory.BottomRallis
end GlobalTheory.BottomRallis
end
end


