-- Prove2me | Definitions.hex_87.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurLemmaEquivariantPairBoundedFunctionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurLemmaEquivariantPairBoundedFunctionsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:02:43.884098+00:00
-- url     : https://prove2.me/theorems/87d673be-0400-57e0-bca0-5aa211c64a6a
-- title:
--   Schur Lemma Equivariant Pair Bounded Functions Statement
-- statement:
--   Definitions and structural lemmas for Schur Lemma Equivariant Pair Bounded Functions Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurLemmaEquivariantPairBoundedFunctionsStatement.lean

import Mathlib
import Definitions.hex_9c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurLemmaEquivariantPairBoundedFunctions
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


