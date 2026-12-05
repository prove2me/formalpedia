-- Prove2me | Definitions.hex_76.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsInnerProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsInnerProductStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T23:10:18.221474+00:00
-- url     : https://prove2.me/theorems/76b7a126-1b6c-533d-b09d-9292eb5ee895
-- title:
--   Smooth Vectors Inner Product Statement
-- statement:
--   Definitions and structural lemmas for Smooth Vectors Inner Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothVectorsInnerProductStatement.lean

import Mathlib
import Definitions.hex_5b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsInnerProduct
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


