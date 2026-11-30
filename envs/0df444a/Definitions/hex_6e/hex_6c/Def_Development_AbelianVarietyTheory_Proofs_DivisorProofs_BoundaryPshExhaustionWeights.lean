-- Prove2me | Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeights
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeights
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:53:30.30901+00:00
-- url     : https://prove2.me/theorems/6e6cee6e-4674-4830-8d4b-a014ec475854
-- title:
--   Boundary Psh Exhaustion Weights
-- statement:
--   Definitions and structural lemmas for Boundary Psh Exhaustion Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPshExhaustionWeights.lean

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
import Definitions.hex_88.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmoothStatement
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPshStatement
import Definitions.hex_71.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
namespace GlobalTheory.PoincareTrunc
open Filter Topology
open scoped ContDiff
end GlobalTheory.PoincareTrunc
namespace GlobalTheory.PoincareTrunc
open Filter Topology
open scoped ContDiff
end GlobalTheory.PoincareTrunc
namespace GlobalTheory.PoincareTrunc
end GlobalTheory.PoincareTrunc


