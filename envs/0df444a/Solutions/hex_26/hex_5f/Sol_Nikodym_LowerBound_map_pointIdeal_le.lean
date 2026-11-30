-- Prove2me | solution 1 for Nikodym.LowerBound.map_pointIdeal_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:48:58.429667+00:00
-- url     : https://prove2.me/submissions/544bc5a8-dfee-4f83-97a7-eb07cfaf1f2e

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Theorems.hex_77.hex_55.Thm_Nikodym_LowerBound_lineRes_X_sub_C
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_4f.hex_00.Thm_Nikodym_LowerBound_pointIdeal_eq_span
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (b v : Fin d → K) (a : K) :
    (pointIdeal (b + a • v)).map (lineRes b v : MvPolynomial (Fin d) K →+* Polynomial K) ≤
      Ideal.span {Polynomial.X - Polynomial.C a} := by
  rw [pointIdeal_eq_span, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  change lineRes b v (X i - C ((b + a • v) i)) ∈ _
  have hi : (b + a • v) i = b i + a * v i := by
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hi, lineRes_X_sub_C]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
end Nikodym.LowerBound
