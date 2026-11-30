-- Prove2me | solution 1 for GlobalTheory.ModularLattice.span_eq_top_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:02:27.784342+00:00
-- url     : https://prove2.me/submissions/c5d3e86d-b12a-4d70-b00f-703b705c9c6b

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
variable {d : ℕ}
namespace GlobalTheory.ModularLattice
theorem _root_.solution {L M : Submodule (𝓞 E) (Fin d → E)} (hL : Submodule.span E (L : Set (Fin d → E)) = ⊤)
    {t : E} (ht : t ≠ 0) (hM : ∀ y ∈ L, t • y ∈ M) : Submodule.span E (M : Set (Fin d → E)) = ⊤ := by
  rw [eq_top_iff, ← hL, Submodule.span_le]
  intro y hy
  have : y = t⁻¹ • t • y := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hM y hy))
end GlobalTheory.ModularLattice
