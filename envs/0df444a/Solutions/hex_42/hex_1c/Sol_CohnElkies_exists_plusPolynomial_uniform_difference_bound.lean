-- Prove2me | solution 1 for CohnElkies.exists_plusPolynomial_uniform_difference_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:37:30.968836+00:00
-- url     : https://prove2.me/submissions/c42afdae-42b8-44d6-b160-aa2eaaea55b9

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
import Theorems.hex_51.hex_9b.Thm_CohnElkies_plusPolynomial_imaginary_norm_ge_beta
import Theorems.hex_dc.hex_6b.Thm_CohnElkies_exists_plusPolynomial_uniform_difference_ratio

set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter Set
open scoped Topology
namespace CohnElkies
theorem _root_.solution
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : ℝ, -1 ≤ u → ∀ T : ℝ,
        ‖plusPolynomial ε
            ((T : ℂ) + Complex.I * (u : ℂ)) -
          plusPolynomial ε (Complex.I * (u : ℂ))‖ ≤
          C * (|T| + |T| ^ 3) *
            ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_plusPolynomial_uniform_difference_ratio hε
  refine ⟨C, hC, ?_⟩
  intro u hu T
  have hden : 0 <
      ‖plusPolynomial ε (Complex.I * (u : ℂ))‖ :=
    (beta_pos hε).trans_le
      (plusPolynomial_imaginary_norm_ge_beta hε hu)
  exact (div_le_iff₀ hden).mp (hbound u hu T)
end CohnElkies
