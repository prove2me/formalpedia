-- Prove2me | Definitions.hex_2a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsPrincipalDivisor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsPrincipalDivisor
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:40:44.372168+00:00
-- url     : https://prove2.me/theorems/2a1e129a-9927-5065-b197-88706406ee1b
-- title:
--   Sections Principal Divisor
-- statement:
--   Definitions and structural lemmas for Sections Principal Divisor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsPrincipalDivisor.lean

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_a0.hex_fb.Thm_GlobalTheory_Cartier_CartierDiv_algebraMap_top
import Theorems.hex_81.hex_c1.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_principal
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
namespace GlobalTheory
theorem sections_principal (X : Scheme.{0}) [IsIntegral X] (g : X.functionFieldˣ) :
    (principal g).sections = Submodule.span Γ(X, ⊤) {(g : X.functionField)⁻¹} := by
  ext f
  rw [mem_sections, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_fnOf_eq (U := ⊤) trivial fun x _ =>
      (isEqn_principal g x).regularAt_iff.1 (h x)
    refine ⟨a, ?_⟩
    rw [Algebra.smul_def, algebraMap_top, ha, mul_assoc, mul_inv_cancel₀ g.ne_zero, mul_one]
  · rintro ⟨a, rfl⟩ x
    rw [(isEqn_principal g x).regularAt_iff, Algebra.smul_def, mul_assoc,
      inv_mul_cancel₀ g.ne_zero, mul_one, algebraMap_top]
    exact regAt_fnOf (U := ⊤) trivial trivial a
example : ∀ (X : Scheme.{0}) [IsIntegral X] (g : X.functionFieldˣ),
    (principal g).sections = Submodule.span Γ(X, ⊤) {(g : X.functionField)⁻¹} := sections_principal
end GlobalTheory


