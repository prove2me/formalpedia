-- Prove2me | Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:54:09.352669+00:00
-- url     : https://prove2.me/theorems/841ad2ab-74f1-5c9f-b242-4ac655483216
-- title:
--   Unipotent Level Nilpotent
-- statement:
--   Definitions and structural lemmas for Unipotent Level Nilpotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
namespace GlobalTheory.UnipVol
section Group
end Group
section Poly
open Polynomial
end Poly
section Unip
variable {k : Type} [CommRing k] {n c : ℕ}
abbrev T (V : Type) [AddCommGroup V] [Module k V] : (V ≃ₗ[k] V) →* Module.End k V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom
end Unip
section Stab
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Stab
end GlobalTheory.UnipVol


