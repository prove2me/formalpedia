-- Prove2me | Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnipotentMeanThetaLiftEqOrbitIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnipotentMeanThetaLiftEqOrbitIntegral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:05:45.954302+00:00
-- url     : https://prove2.me/theorems/11a9b529-6b22-50d4-9100-c84282dc0c6b
-- title:
--   Unipotent Mean Theta Lift Eq Orbit Integral
-- statement:
--   Definitions and structural lemmas for Unipotent Mean Theta Lift Eq Orbit Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnipotentMeanThetaLiftEqOrbitIntegral.lean

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelMeanEqOrbitSumMeanStatement
import Definitions.hex_fa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaTermSeriesSummableModerateGrowthUniformStatement
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedThetaSeriesTermsLawsUnipotentRationalStatement
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_6a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspRapidDecayOfSobolev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ENNReal NNReal
namespace GlobalTheory.Unf
end GlobalTheory.Unf


