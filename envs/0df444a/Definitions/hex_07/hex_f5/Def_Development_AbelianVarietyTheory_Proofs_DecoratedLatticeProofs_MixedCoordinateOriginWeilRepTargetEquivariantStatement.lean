-- Prove2me | Definitions.hex_07.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateOriginWeilRepTargetEquivariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateOriginWeilRepTargetEquivariantStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:41:01.663982+00:00
-- url     : https://prove2.me/theorems/07f56dcb-c7a7-5e30-a40f-c6c12b3fc997
-- title:
--   Mixed Coordinate Origin Weil Rep Target Equivariant Statement
-- statement:
--   Definitions and structural lemmas for Mixed Coordinate Origin Weil Rep Target Equivariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MixedCoordinateOriginWeilRepTargetEquivariantStatement.lean

import Mathlib
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateOriginWeilRepTargetEquivariant
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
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


