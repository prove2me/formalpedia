-- Prove2me | Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarLintegralMulRightLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarLintegralMulRightLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T21:31:16.111387+00:00
-- url     : https://prove2.me/theorems/d6714aa7-13ca-4025-9f7b-ba52981d70e4
-- title:
--   Haar Lintegral Mul Right Le
-- statement:
--   Definitions and structural lemmas for Haar Lintegral Mul Right Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarLintegralMulRightLe.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace GlobalTheory.HaarRightTranslate
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
end HaarRightTranslate
end GlobalTheory


