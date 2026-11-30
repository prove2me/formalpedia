-- Prove2me | Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:01.619057+00:00
-- url     : https://prove2.me/theorems/c67bbd46-a86d-50f2-999d-7c9e03a4d17b
-- title:
--   Complex Conj Frobenius Depth Content Bound Proof
-- statement:
--   Definitions and structural lemmas for Complex Conj Frobenius Depth Content Bound Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ComplexConjFrobeniusDepthContentBoundProof.lean

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
namespace GlobalTheory.GoodDepth.ConjPkg
def expEven (n x : ℕ) (ga : ZMod 2 → ℕ → ℕ) : ZMod 2 → ℕ → ℕ :=
  fun a k => if a = 0 then (if k = n then x else ga 0 k) else 0
def expOdd (ga : ZMod 2 → ℕ → ℕ) : ZMod 2 → ℕ → ℕ := fun a k => if a = 1 then ga 1 k else 0
end GlobalTheory.GoodDepth.ConjPkg


