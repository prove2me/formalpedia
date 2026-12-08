-- Prove2me | Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepTwistLevelContainsPrincipalCongruence
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepTwistLevelContainsPrincipalCongruence
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T04:14:44.168051+00:00
-- url     : https://prove2.me/theorems/f26860f5-d975-5318-9646-d447f965f0d5
-- title:
--   Last Step Twist Level Contains Principal Congruence
-- statement:
--   Definitions and structural lemmas for Last Step Twist Level Contains Principal Congruence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepTwistLevelContainsPrincipalCongruence.lean

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NeZeroTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.ColAd Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TopCh
open GlobalTheory.TopStep
open GlobalTheory.Mem.Col2.PtExist (mat)
section Loc
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
end Loc
end GlobalTheory.Mem.Col2.TopCh
namespace GlobalTheory.Mem.Col2.TC
end GlobalTheory.Mem.Col2.TC
end


