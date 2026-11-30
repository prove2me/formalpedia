-- Prove2me | Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:02:54.583471+00:00
-- url     : https://prove2.me/theorems/e9f661e1-be95-57cd-9631-f6dd06d9745a
-- title:
--   Subsingleton Complex
-- statement:
--   Definitions and structural lemmas for Subsingleton Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SubsingletonComplex.lean

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LKTorus.Model
open Complex
def conjC : ℂ →ₐ[ℝ] ℂ := (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)
def conjCC : (ℂ × ℂ) →ₐ[ℝ] (ℂ × ℂ) := AlgHom.prodMap conjC conjC
theorem conjCC_apply (z : ℂ × ℂ) : conjCC z = ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) := rfl
def u : (ℂ × ℂ)ˣ := ⟨(1, -1), (1, -1), by ext <;> simp, by ext <;> simp⟩
theorem u_mem : u ∈ fixU ℝ conjCC := by
  show conjCC ((1, -1) : ℂ × ℂ) = (1, -1)
  simp [conjCC_apply]
end GlobalTheory.LKTorus.Model


