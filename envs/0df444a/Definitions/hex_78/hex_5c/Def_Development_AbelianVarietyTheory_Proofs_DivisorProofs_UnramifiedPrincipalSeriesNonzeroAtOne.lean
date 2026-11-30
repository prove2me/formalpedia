-- Prove2me | Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:03:43.207884+00:00
-- url     : https://prove2.me/theorems/785c0b82-349e-457b-a858-e5a2371d2f63
-- title:
--   Unramified Principal Series Nonzero At One
-- statement:
--   Definitions and structural lemmas for Unramified Principal Series Nonzero At One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesNonzeroAtOne.lean

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
namespace GlobalTheory.PrinTwo.Spher
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
local notation "E₂" => two (stdSum (rfl : 1 + 1 = 1 + 1))
def leftChar (μ₁ μ₂ : kˣ →* ℂˣ) : parab k E₂ →* ℂˣ :=
  (deltaHalf k (Two (Fin 1) (Fin 1))).comp (leviProj k E₂) *
    (detChar (Fin 1) μ₁).comp
      ((Pi.evalMonoidHom (fun x => GL (Two (Fin 1) (Fin 1) x) k) false).comp (leviProj k E₂)) *
    (detChar (Fin 1) μ₂).comp
      ((Pi.evalMonoidHom (fun x => GL (Two (Fin 1) (Fin 1) x) k) true).comp (leviProj k E₂))
end GlobalTheory.PrinTwo.Spher
namespace GlobalTheory.PrinTwo
open Spher
end GlobalTheory.PrinTwo


