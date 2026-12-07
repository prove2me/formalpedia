-- Prove2me | Definitions.hex_61.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiKernelEqWeilRepresentationApplyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiKernelEqWeilRepresentationApplyStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T20:57:44.276015+00:00
-- url     : https://prove2.me/theorems/61cc6227-37bd-5ea5-9196-75a13e819ecf
-- title:
--   Fourier Jacobi Kernel Eq Weil Representation Apply Statement
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi Kernel Eq Weil Representation Apply Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiKernelEqWeilRepresentationApplyStatement.lean

import Mathlib
import Definitions.hex_45.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiKernelEqWeilRepresentationApply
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


