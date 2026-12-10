-- Prove2me | Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelMeanEqOrbitSumMeanStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelMeanEqOrbitSumMeanStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T10:24:36.199747+00:00
-- url     : https://prove2.me/theorems/96267fa3-80c0-51c3-bf79-86e16ea56e2e
-- title:
--   Theta Kernel Mean Eq Orbit Sum Mean Statement
-- statement:
--   Definitions and structural lemmas for Theta Kernel Mean Eq Orbit Sum Mean Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaKernelMeanEqOrbitSumMeanStatement.lean

import Mathlib
import Definitions.hex_b8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelMeanEqOrbitSumMean
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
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


