-- Prove2me | Definitions.hex_67.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralTsumNormalEigenfunctionsEqZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralTsumNormalEigenfunctionsEqZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T21:03:12.704375+00:00
-- url     : https://prove2.me/theorems/6714b870-cae6-5393-a943-a3f40a6b1976
-- title:
--   Integral Tsum Normal Eigenfunctions Eq Zero Statement
-- statement:
--   Definitions and structural lemmas for Integral Tsum Normal Eigenfunctions Eq Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralTsumNormalEigenfunctionsEqZeroStatement.lean

import Mathlib
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralTsumNormalEigenfunctionsEqZero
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


