-- Prove2me | Definitions.hex_f1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodEvaluationUnfoldingOfWittDescentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodEvaluationUnfoldingOfWittDescentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:06:30.500704+00:00
-- url     : https://prove2.me/theorems/f152fe85-0383-51c2-a1d7-59ec3396296c
-- title:
--   Bessel Period Evaluation Unfolding Of Witt Descent Statement
-- statement:
--   Definitions and structural lemmas for Bessel Period Evaluation Unfolding Of Witt Descent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselPeriodEvaluationUnfoldingOfWittDescentStatement.lean

import Mathlib
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodEvaluationUnfoldingOfWittDescent
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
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


