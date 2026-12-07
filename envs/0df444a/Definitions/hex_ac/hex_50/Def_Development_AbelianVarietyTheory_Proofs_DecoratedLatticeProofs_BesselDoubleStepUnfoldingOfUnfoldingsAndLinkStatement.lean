-- Prove2me | Definitions.hex_ac.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselDoubleStepUnfoldingOfUnfoldingsAndLinkStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselDoubleStepUnfoldingOfUnfoldingsAndLinkStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T21:25:51.70157+00:00
-- url     : https://prove2.me/theorems/ac509e22-6c1d-56ab-8bcd-bcc8102ba298
-- title:
--   Bessel Double Step Unfolding Of Unfoldings And Link Statement
-- statement:
--   Definitions and structural lemmas for Bessel Double Step Unfolding Of Unfoldings And Link Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselDoubleStepUnfoldingOfUnfoldingsAndLinkStatement.lean

import Mathlib
import Definitions.hex_9a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselDoubleStepUnfoldingOfUnfoldingsAndLink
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


