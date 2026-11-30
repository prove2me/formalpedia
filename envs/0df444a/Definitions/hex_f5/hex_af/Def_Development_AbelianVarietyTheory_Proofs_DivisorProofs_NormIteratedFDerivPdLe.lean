-- Prove2me | Definitions.hex_f5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivPdLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivPdLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T19:24:28.507829+00:00
-- url     : https://prove2.me/theorems/f5af2c65-255b-49f7-adcd-4e1970e9411d
-- title:
--   Norm Iterated FDeriv Pd Le
-- statement:
--   Definitions and structural lemmas for Norm Iterated FDeriv Pd Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormIteratedFDerivPdLe.lean

import Mathlib
import Definitions.hex_38.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTemperateGrowthElim
import Definitions.hex_04.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClmSupBound
import Definitions.hex_6f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormTranslateSubLineDerivLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SliceSchwartz GlobalTheory.SliceOp
open scoped ContDiff
noncomputable section
namespace GlobalTheory.SliceTaylor
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
end GlobalTheory.SliceTaylor


