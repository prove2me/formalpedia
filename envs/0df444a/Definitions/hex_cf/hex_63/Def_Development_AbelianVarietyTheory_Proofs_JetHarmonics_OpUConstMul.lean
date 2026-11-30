-- Prove2me | Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:39:25.209842+00:00
-- url     : https://prove2.me/theorems/cf63fa97-9682-4a22-af20-82db9dd85811
-- title:
--   Op UConst Mul
-- statement:
--   Definitions and structural lemmas for Op UConst Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/OpUConstMul.lean

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
namespace GlobalTheory.HeisOps
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
end GlobalTheory.HeisOps


