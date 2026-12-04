-- Prove2me | Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepsEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepsEquiv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:59:22.938809+00:00
-- url     : https://prove2.me/theorems/59defcb7-1bbb-58ca-8735-3a79da9e34ba
-- title:
--   Sum Reps Equiv
-- statement:
--   Definitions and structural lemmas for Sum Reps Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumRepsEquiv.lean

import Mathlib
import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaInter
noncomputable section
namespace GlobalTheory.KerLaw
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ}
end GlobalTheory.KerLaw


