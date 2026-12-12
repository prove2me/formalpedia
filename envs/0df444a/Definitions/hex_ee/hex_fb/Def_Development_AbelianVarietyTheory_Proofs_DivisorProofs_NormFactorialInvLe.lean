-- Prove2me | Definitions.hex_ee.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorialInvLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorialInvLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:23:40.183838+00:00
-- url     : https://prove2.me/theorems/eefb489f-6fdf-5102-a79c-e14f36ee80f4
-- title:
--   Norm Factorial Inv Le
-- statement:
--   Definitions and structural lemmas for Norm Factorial Inv Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorialInvLe.lean

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD)
namespace GlobalTheory.JetExp
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
end GlobalTheory.JetExp


