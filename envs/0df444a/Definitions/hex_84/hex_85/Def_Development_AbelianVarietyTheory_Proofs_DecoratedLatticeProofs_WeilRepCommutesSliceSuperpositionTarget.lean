-- Prove2me | Definitions.hex_84.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepCommutesSliceSuperpositionTarget
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepCommutesSliceSuperpositionTarget
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T05:58:33.518695+00:00
-- url     : https://prove2.me/theorems/8485594b-4a33-580e-bbad-40a32eeb800b
-- title:
--   Weil Rep Commutes Slice Superposition Target
-- statement:
--   Definitions and structural lemmas for Weil Rep Commutes Slice Superposition Target, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilRepCommutesSliceSuperpositionTarget.lean

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousIsotropicSandwichMeanTranslation
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorIntegralCommOfBoundedFiniteMeasureStatement
import Definitions.hex_f3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunSuperpositionTargetOrthSummandStatement
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorTargetSummandPreservesThetaFunctionsStatement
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
noncomputable section
namespace GlobalTheory.SliceSumTarget
end GlobalTheory.SliceSumTarget


