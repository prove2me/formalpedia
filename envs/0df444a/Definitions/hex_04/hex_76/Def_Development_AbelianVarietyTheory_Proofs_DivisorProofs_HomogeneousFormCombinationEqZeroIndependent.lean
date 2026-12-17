-- Prove2me | Definitions.hex_04.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormCombinationEqZeroIndependent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormCombinationEqZeroIndependent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:24.164639+00:00
-- url     : https://prove2.me/theorems/0476fb51-f7d2-5539-b651-f6e69763ee7b
-- title:
--   Homogeneous Form Combination Eq Zero Independent
-- statement:
--   Definitions and structural lemmas for Homogeneous Form Combination Eq Zero Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousFormCombinationEqZeroIndependent.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HSAmp.HomInj
def dehom (D : ℕ) : MvPolynomial (Fin (D + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin D) ℤ :=
  aeval (Fin.cons 1 X)
end GlobalTheory.HSAmp.HomInj
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp


