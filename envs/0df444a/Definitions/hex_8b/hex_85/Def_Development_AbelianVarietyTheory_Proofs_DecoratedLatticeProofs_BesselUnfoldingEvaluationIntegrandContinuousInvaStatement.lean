-- Prove2me | Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingEvaluationIntegrandContinuousInvaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingEvaluationIntegrandContinuousInvaStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:27:28.042288+00:00
-- url     : https://prove2.me/theorems/8b859dbc-6b50-51c6-b482-bb5e094de642
-- title:
--   Bessel Unfolding Evaluation Integrand Continuous Inva Statement
-- statement:
--   Definitions and structural lemmas for Bessel Unfolding Evaluation Integrand Continuous Inva Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselUnfoldingEvaluationIntegrandContinuousInvaStatement.lean

import Mathlib
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingEvaluationIntegrandContinuousInva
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


