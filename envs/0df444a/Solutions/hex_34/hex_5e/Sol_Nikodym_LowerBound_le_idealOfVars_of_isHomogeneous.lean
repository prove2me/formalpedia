-- Prove2me | solution 1 for Nikodym.LowerBound.le_idealOfVars_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:44:59.713599+00:00
-- url     : https://prove2.me/submissions/34cbdebb-b59a-4e1c-ad2b-913342f6c35b

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_f0.hex_fb.Thm_Nikodym_LowerBound_eq_top_of_C_mem

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ K)) (hJ' : J ≠ ⊤) : J ≤ idealOfVars σ K := by
  intro x hx
  have h0 := homogeneousComponent_mem_of_mem hJ hx 0
  rw [homogeneousComponent_zero] at h0
  have hc : coeff 0 x = 0 := by
    by_contra hc
    exact hJ' (eq_top_of_C_mem hc h0)
  rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff']
  intro d hd
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hd
  rw [hd]
  exact hc
end Nikodym.LowerBound
