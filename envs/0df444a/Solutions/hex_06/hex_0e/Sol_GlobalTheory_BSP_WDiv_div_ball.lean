-- Prove2me | solution 1 for GlobalTheory.BSP.WDiv.div_ball
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:18:18.076342+00:00
-- url     : https://prove2.me/submissions/18d4b18e-f518-4911-882b-4bd3f621304d

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOnePropertiesStatement
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisin
import Theorems.hex_c0.hex_a1.Thm_GlobalTheory_BSP_WDiv_Div_add
import Theorems.hex_b7.hex_db.Thm_GlobalTheory_BSP_WDiv_Div_lmul
import Theorems.hex_9c.hex_2a.Thm_GlobalTheory_BSP_WDiv_Div_mono
import Theorems.hex_34.hex_5f.Thm_GlobalTheory_BSP_WDiv_Div_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.WDiv
variable (l : ℕ) {R : Type} [CommRing R] (ρ : ℝ≥0) (E : R⟦X⟧) (e : ℕ)
variable {l ρ E e}
theorem solution (hl : 0 < l) (hρ0 : 0 < ρ)
    (hm : ∀ (b : ℕ) (a : R⟦X⟧), Div l ρ E e ((ρ : ℝ) ^ b / (ρ : ℝ) ^ e) (algebraMap R⟦X⟧ _ (X ^ b * a)))
    {r : ℝ} {y} (hy : y ∈ ball l (X : R⟦X⟧) ρ r) : ∀ a : R⟦X⟧, Div l ρ E e (r / (ρ : ℝ) ^ e) (a • y) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have h0 : (0 : ℝ) < ρ := hρ0
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, c, h1, rfl⟩ := hx
    intro s
    have := (hm b s).lmul hl a c
    refine Div.mono (by convert this using 1; simp only [Algebra.smul_def, map_mul]; ring) ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    exact h1
  | zero => intro a; rw [smul_zero]; exact Div.zero
  | add x y _ _ hx hy => intro a; rw [smul_add]; exact (hx a).add (hy a)
  | smul a x _ hx => intro s; rw [smul_smul]; exact hx _
