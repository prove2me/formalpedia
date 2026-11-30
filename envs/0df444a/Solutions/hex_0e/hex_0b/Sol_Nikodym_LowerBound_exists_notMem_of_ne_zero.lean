-- Prove2me | solution 1 for Nikodym.LowerBound.exists_notMem_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:28:49.155474+00:00
-- url     : https://prove2.me/submissions/1f08fba2-b0cd-477f-baa1-67ca642512c3

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Theorems.hex_a1.hex_7a.Thm_Nikodym_LowerBound_exists_repr_of_mem_restrictionSpace

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {v : MvPolynomial (Fin d) K ⧸ I}
    (hv : v ∈ restrictionSpace I t) (hv0 : v ≠ 0) :
    ∃ f ∈ restrictTotalDegree (Fin d) K t, f ∉ I ∧ Ideal.Quotient.mk I f = v := by
  obtain ⟨f, hf, rfl⟩ := exists_repr_of_mem_restrictionSpace hv
  refine ⟨f, hf, fun hfI ↦ hv0 ?_, rfl⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hfI
end Nikodym.LowerBound
