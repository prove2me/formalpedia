-- Prove2me | solution 2 for Nikodym.LowerBound.lineIdeal_le_lineIdeal_reparam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:05:18.347324+00:00
-- url     : https://prove2.me/submissions/7bd42594-3967-4f1e-b88f-a98682d59755

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem solution (a c : K) :
    lineIdeal b v ≤ lineIdeal (b + a • v) (c • v) := by
  intro f hf
  rw [lineIdeal, RingHom.mem_ker] at hf ⊢
  have h : (Polynomial.aeval (Polynomial.C a + Polynomial.C c * Polynomial.X)).comp (lineRes b v) =
      lineRes (b + a • v) (c • v) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lineRes, Polynomial.C_add, Polynomial.C_mul]
    ring
  have := congrArg (fun φ : MvPolynomial (Fin d) K →ₐ[K] Polynomial K => φ f) h
  simp only [AlgHom.comp_apply] at this
  rw [← this]
  have hf' : (lineRes b v) f = 0 := hf
  rw [hf', map_zero]

