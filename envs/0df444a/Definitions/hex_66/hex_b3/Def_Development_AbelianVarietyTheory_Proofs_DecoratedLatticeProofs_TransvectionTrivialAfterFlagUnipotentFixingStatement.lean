-- Prove2me | Definitions.hex_66.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionTrivialAfterFlagUnipotentFixingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionTrivialAfterFlagUnipotentFixingStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T20:57:18.591316+00:00
-- url     : https://prove2.me/theorems/66b30d4a-7a2d-5298-abd4-b7aba9e84b73
-- title:
--   Transvection Trivial After Flag Unipotent Fixing Statement
-- statement:
--   Definitions and structural lemmas for Transvection Trivial After Flag Unipotent Fixing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TransvectionTrivialAfterFlagUnipotentFixingStatement.lean

import Mathlib
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionTrivialAfterFlagUnipotentFixing
import Definitions.hex_e8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionLemmaOfWittCoreDescentStatement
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


