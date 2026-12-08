-- Prove2me | Definitions.hex_f1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittMixedCoordinateWeilTranslateCompactMajorantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittMixedCoordinateWeilTranslateCompactMajorantStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T06:56:46.294386+00:00
-- url     : https://prove2.me/theorems/f1f20020-1559-5517-9163-92e9f4c97150
-- title:
--   Witt Mixed Coordinate Weil Translate Compact Majorant Statement
-- statement:
--   Definitions and structural lemmas for Witt Mixed Coordinate Weil Translate Compact Majorant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittMixedCoordinateWeilTranslateCompactMajorantStatement.lean

import Mathlib
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittMixedCoordinateWeilTranslateCompactMajorant
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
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
open scoped ComplexOrder ENNReal NNReal ContDiff


