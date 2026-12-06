-- Prove2me | Definitions.hex_4e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHighestWeightKTypeMap
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHighestWeightKTypeMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:46:30.965783+00:00
-- url     : https://prove2.me/theorems/4e53e9c2-07cc-5ee6-b6f0-9f62a333509e
-- title:
--   Exists Highest Weight KType Map
-- statement:
--   Definitions and structural lemmas for Exists Highest Weight KType Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHighestWeightKTypeMap.lean

import Mathlib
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
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockTargetGlActionCompactPreservesJointHarmonics
import Definitions.hex_51.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CommonEigenvector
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
noncomputable section
namespace GlobalTheory.KHwExist
open scoped Classical
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.LowestKType
variable {D : D7} {n m : ℕ}
def pol (τ : D.what₂.Tau) (a b : Fin m) : Derivation ℂ (PolF D m n) (PolF D m n) :=
  ∑ j : Fin n, (X (τ, a, j) : PolF D m n) • pderiv (τ, b, j)
end GlobalTheory.KHwExist
namespace GlobalTheory.KHwExist
open scoped Classical
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.LowestKType
variable {D : D7} {n m : ℕ}
end GlobalTheory.KHwExist
namespace GlobalTheory.KHwExist
open scoped Classical
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.LowestKType
variable {D : D7} {n m : ℕ}
abbrev polE (τ : D.what₂.Tau) (a b : Fin m) : Module.End ℂ (PolF D m n) :=
  ((pol τ a b : Derivation ℂ (PolF D m n) (PolF D m n)) : Module.End ℂ (PolF D m n))
end GlobalTheory.KHwExist
namespace GlobalTheory.KHwExist
end GlobalTheory.KHwExist
namespace GlobalTheory.KHwExist
open scoped Classical
open GlobalTheory.LowestKType
end GlobalTheory.KHwExist


