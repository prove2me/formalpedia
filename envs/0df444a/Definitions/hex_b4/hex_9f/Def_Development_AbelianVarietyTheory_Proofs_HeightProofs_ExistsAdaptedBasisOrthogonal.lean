-- Prove2me | Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedBasisOrthogonal
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedBasisOrthogonal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:25:10.472047+00:00
-- url     : https://prove2.me/theorems/b49f0473-139b-5fcf-8ad4-798d38e969b9
-- title:
--   Exists Adapted Basis Orthogonal
-- statement:
--   Definitions and structural lemmas for Exists Adapted Basis Orthogonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAdaptedBasisOrthogonal.lean

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FockCompare
end GlobalTheory.FockCompare


