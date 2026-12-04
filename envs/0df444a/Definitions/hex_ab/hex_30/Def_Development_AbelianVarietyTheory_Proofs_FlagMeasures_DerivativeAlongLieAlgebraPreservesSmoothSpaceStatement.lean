-- Prove2me | Definitions.hex_ab.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivativeAlongLieAlgebraPreservesSmoothSpaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivativeAlongLieAlgebraPreservesSmoothSpaceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:42.933903+00:00
-- url     : https://prove2.me/theorems/ab307994-eb1e-5177-bc24-930f7ce10c79
-- title:
--   Derivative Along Lie Algebra Preserves Smooth Space Statement
-- statement:
--   Definitions and structural lemmas for Derivative Along Lie Algebra Preserves Smooth Space Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivativeAlongLieAlgebraPreservesSmoothSpaceStatement.lean

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivativeAlongLieAlgebraPreservesSmoothSpace
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar


