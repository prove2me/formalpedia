-- Prove2me | Definitions.hex_ea.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPlaceInvariantFormOfWittCore
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPlaceInvariantFormOfWittCore
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T01:01:21.645582+00:00
-- url     : https://prove2.me/theorems/ea7bc074-241c-5ecc-b28f-975510ed1fa9
-- title:
--   Exists Split Place Invariant Form Of Witt Core
-- statement:
--   Definitions and structural lemmas for Exists Split Place Invariant Form Of Witt Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSplitPlaceInvariantFormOfWittCore.lean

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_cf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceHalfAdelicMatrixAddSubgroup
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
import Definitions.hex_9f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HalfAvgLinear
import Definitions.hex_d1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralTranslate
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralCompAddEquivEqSmul
import Definitions.hex_0b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplOExtXExtY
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
namespace GlobalTheory.SplitPlaceForm
end GlobalTheory.SplitPlaceForm


