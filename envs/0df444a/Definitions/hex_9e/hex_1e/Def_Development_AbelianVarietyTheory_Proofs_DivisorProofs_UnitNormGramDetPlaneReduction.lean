-- Prove2me | Definitions.hex_9e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetPlaneReduction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetPlaneReduction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:47:51.567111+00:00
-- url     : https://prove2.me/theorems/9e1ee86d-8bfd-5775-9124-00b6f03867c1
-- title:
--   Unit Norm Gram Det Plane Reduction
-- statement:
--   Definitions and structural lemmas for Unit Norm Gram Det Plane Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetPlaneReduction.lean

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.PlaneNormReduce
section Alg
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Alg
end GlobalTheory.PlaneNormReduce


