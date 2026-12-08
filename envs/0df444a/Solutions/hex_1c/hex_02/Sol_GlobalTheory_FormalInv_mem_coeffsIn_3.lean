-- Prove2me | solution 3 for GlobalTheory.FormalInv.mem_coeffsIn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:09:49.383896+00:00
-- url     : https://prove2.me/submissions/f437f6fd-415b-48fa-a3ce-04b555cb3491

import Mathlib
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries Finsupp
noncomputable section
open GlobalTheory GlobalTheory.FormalInv
variable {σ τ υ ι : Type*} {R : Type*} [CommRing R]
theorem solution {κ : Type*} {S : Subring R} {w : κ → σ → ℕ} {g : κ → ℕ}
    {f : MvPowerSeries σ R} :
    f ∈ coeffsIn S w g ↔ ∀ d, (∀ k, weight (w k) d < g k) → coeff d f ∈ S := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold coeffsIn; try unfold weight; try unfold coeff; first | tauto | simp_all | grind | aesop)
