-- Prove2me | Definitions.hex_b1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodDoubleStepUnfoldingOfDescent
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodDoubleStepUnfoldingOfDescent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:25:08.456286+00:00
-- url     : https://prove2.me/theorems/b10f1823-ef12-5472-9238-2a65d597e132
-- title:
--   Bessel Period Double Step Unfolding Of Descent
-- statement:
--   Definitions and structural lemmas for Bessel Period Double Step Unfolding Of Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselPeriodDoubleStepUnfoldingOfDescent.lean

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodThetaLiftUnfoldingStatement
import Definitions.hex_e2.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiPeriodUnfoldingOfWittDescentStatement
import Definitions.hex_ac.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselDoubleStepUnfoldingOfUnfoldingsAndLinkStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_b6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiHandOffAutomorphicStatement
import Definitions.hex_98.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLevelStepFourierJacobiPeriodLinkStatement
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
namespace GlobalTheory.Unf
end GlobalTheory.Unf


