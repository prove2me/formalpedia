-- Prove2me | Definitions.hex_09.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedThetaSeriesRapidDecay
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedThetaSeriesRapidDecay
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T01:33:46.605611+00:00
-- url     : https://prove2.me/theorems/09de2d85-0906-5657-9616-c184e9c564b6
-- title:
--   Mixed Theta Series Rapid Decay
-- statement:
--   Definitions and structural lemmas for Mixed Theta Series Rapid Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedThetaSeriesRapidDecay.lean

import Mathlib
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_1c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergTranslateThetaContinuousDifferentiable
import Definitions.hex_bc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualDirectionDerivativeMixedCoordinateBound
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergSupSobolevSeminormThetaLaws
import Definitions.hex_a0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsBis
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
open Formalism.IndefR.Datum
open GlobalTheory.Grid
noncomputable section
namespace GlobalTheory.MixWeight
end GlobalTheory.MixWeight
namespace GlobalTheory.MixWeight
open GlobalTheory.MixModel
variable {D : D7}
end GlobalTheory.MixWeight
end


