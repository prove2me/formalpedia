-- Prove2me | Definitions.hex_49.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelSiegelSetLeTorusPowerHeight
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelSiegelSetLeTorusPowerHeight
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T20:59:27.383857+00:00
-- url     : https://prove2.me/theorems/496f46c7-d59c-5a12-87c0-c8d194025bcf
-- title:
--   Theta Kernel Siegel Set Le Torus Power Height
-- statement:
--   Definitions and structural lemmas for Theta Kernel Siegel Set Le Torus Power Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaKernelSiegelSetLeTorusPowerHeight.lean

import Mathlib
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_4a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilThetaLevelPolynomialInHeightStatement
import Definitions.hex_58.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaValueSiegelTorusElementLeSobolevSeminormStatement
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevSeminormWeilThetaPolynomialInHeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped Pointwise
noncomputable section
namespace GlobalTheory.SiegelThetaBound
end GlobalTheory.SiegelThetaBound
end


