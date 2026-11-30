-- Prove2me | solution 2 for Nikodym.LowerBound.lineRes_reparam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:21:06.139432+00:00
-- url     : https://prove2.me/submissions/4eeb7ef7-7a17-4746-8321-908e9edc7d79

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem solution (a c : K) (f : MvPolynomial (Fin d) K) :
    lineRes (b + a • v) (c • v) f =
      (lineRes b v f).comp (Polynomial.C a + Polynomial.C c * Polynomial.X) := by
  have h : (Polynomial.aeval (Polynomial.C a + Polynomial.C c * Polynomial.X)).comp (lineRes b v) =
      lineRes (b + a • v) (c • v) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lineRes, Polynomial.C_add, Polynomial.C_mul]
    ring
  have := congrArg (fun φ : MvPolynomial (Fin d) K →ₐ[K] Polynomial K => φ f) h
  simp only [AlgHom.comp_apply] at this
  rw [← this, Polynomial.comp_eq_aeval]

