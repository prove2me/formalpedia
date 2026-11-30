-- Prove2me | Definitions.hex_1a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:13:42.271841+00:00
-- url     : https://prove2.me/theorems/1af5037e-6a6a-4e9f-b15b-2a2cf5568b99
-- title:
--   Potential Boundary Smooth
-- statement:
--   Definitions and structural lemmas for Potential Boundary Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialBoundarySmooth.lean

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal ContDiff Topology
namespace GlobalTheory.BoundarySmooth
variable {d : ℕ} {X : Type} [TopologicalSpace X]
end GlobalTheory.BoundarySmooth


