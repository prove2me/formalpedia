-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.GNoeth.shiftOp_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:06.574685+00:00
-- url     : https://prove2.me/submissions/e4252674-656c-4a50-b051-451c06eb2949

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_4d.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedNoetherian
import Theorems.hex_4a.hex_ed.Thm_GlobalTheory_CompanionTheory_GE_GNoeth_shiftOp_lof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DirectSum
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.GNoeth
variable {R : Type} [CommRing R] {M : ℕ → Type} [∀ e, AddCommGroup (M e)] [∀ e, Module R (M e)]
theorem solution (T : ∀ e, M e →ₗ[R] M (e + 1)) (y : ⨁ e, M e) :
    shiftOp T y 0 = 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [← DirectSum.lof_eq_of R, shiftOp_lof, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb, add_zero]
