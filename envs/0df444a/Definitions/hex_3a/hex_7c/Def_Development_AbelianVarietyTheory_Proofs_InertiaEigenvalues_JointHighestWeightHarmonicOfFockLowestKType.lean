-- Prove2me | Definitions.hex_3a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JointHighestWeightHarmonicOfFockLowestKType
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JointHighestWeightHarmonicOfFockLowestKType
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:59:12.607993+00:00
-- url     : https://prove2.me/theorems/3a7cc28b-2727-5724-9f2a-1a4929c7ad0e
-- title:
--   Joint Highest Weight Harmonic Of Fock Lowest KType
-- statement:
--   Definitions and structural lemmas for Joint Highest Weight Harmonic Of Fock Lowest KType, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JointHighestWeightHarmonicOfFockLowestKType.lean

import Mathlib
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_3a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZRYRCover
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_0c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActOfMemGfC
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKHwMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
namespace GlobalTheory.JointDict
open GlobalTheory.LowestKType GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators MvPolynomial GlobalTheory.Capelli
variable {D : D7} {n m : ℕ}
end GlobalTheory.JointDict
namespace GlobalTheory.JointDict
open GlobalTheory.LowestKType GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators MvPolynomial GlobalTheory.Capelli GlobalTheory.HarmLine
variable {D : D7} {n m : ℕ}
end GlobalTheory.JointDict
namespace GlobalTheory.JointDict
open GlobalTheory.LowestKType GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators MvPolynomial GlobalTheory.Capelli GlobalTheory.HarmLine
variable {D : D7} {n m : ℕ}
end GlobalTheory.JointDict
namespace GlobalTheory.JointDict
open GlobalTheory.LowestKType GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators MvPolynomial GlobalTheory.Capelli GlobalTheory.HarmLine
variable {D : D7} {n m : ℕ}
def zRow (p : ℕ) (c : Fin (min p m)) : Fin m := ⟨c, lt_of_lt_of_le c.2 (min_le_right _ _)⟩
def yRow (p : ℕ) (d : Fin (m - p)) : Fin m := ⟨m - 1 - d, by have := d.2; omega⟩
end GlobalTheory.JointDict
namespace GlobalTheory.JointDict
open GlobalTheory.LowestKType GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators MvPolynomial GlobalTheory.Capelli GlobalTheory.HarmLine
end GlobalTheory.JointDict


