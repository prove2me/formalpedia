-- Prove2me | Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSuccSpanMultiplication
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSuccSpanMultiplication
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:32:25.354693+00:00
-- url     : https://prove2.me/theorems/c078abf6-ee79-52ba-bf25-980e24732998
-- title:
--   Degree Succ Span Multiplication
-- statement:
--   Definitions and structural lemmas for Degree Succ Span Multiplication, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeSuccSpanMultiplication.lean

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
namespace GlobalTheory.KFixIrr.DegSucc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}
end GlobalTheory.KFixIrr.DegSucc
end


