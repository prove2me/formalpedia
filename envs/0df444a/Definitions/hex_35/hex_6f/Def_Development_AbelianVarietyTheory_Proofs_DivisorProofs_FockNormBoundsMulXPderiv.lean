-- Prove2me | Definitions.hex_35.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockNormBoundsMulXPderiv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockNormBoundsMulXPderiv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:09:07.747049+00:00
-- url     : https://prove2.me/theorems/356f47fd-60dc-52cc-8248-302be1f74e9b
-- title:
--   Fock Norm Bounds Mul XPderiv
-- statement:
--   Definitions and structural lemmas for Fock Norm Bounds Mul XPderiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockNormBoundsMulXPderiv.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
namespace GlobalTheory.FockNormBound
def mfact {σ : Type} (α : σ →₀ ℕ) : ℝ := α.prod (fun _ k => (k.factorial : ℝ))
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}
end GlobalTheory.FockNormBound


