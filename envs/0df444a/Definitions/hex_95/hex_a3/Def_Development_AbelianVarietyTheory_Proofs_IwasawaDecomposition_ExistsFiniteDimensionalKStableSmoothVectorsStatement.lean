-- Prove2me | Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDimensionalKStableSmoothVectorsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDimensionalKStableSmoothVectorsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T18:49:37.392414+00:00
-- url     : https://prove2.me/theorems/95a34071-8320-5566-a9aa-7bbb25f747fb
-- title:
--   Exists Finite Dimensional KStable Smooth Vectors Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Dimensional KStable Smooth Vectors Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteDimensionalKStableSmoothVectorsStatement.lean

import Mathlib
import Definitions.hex_03.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDimensionalKStableSmoothVectors
import Mathlib
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped TensorProduct ContDiff InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar


