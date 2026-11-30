-- Prove2me | solution 1 for Nikodym.LowerBound.homHilbert_anti
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:49:10.519227+00:00
-- url     : https://prove2.me/submissions/1970a3ad-399b-4d10-94da-822566c12cc9

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_bc.hex_06.Thm_P2M_Nikodym_LowerBound_map_mk__eq_map_factor_478a15b2839a

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable [Finite σ]
namespace Nikodym.LowerBound
theorem _root_.solution {A B : Ideal (MvPolynomial σ K)} (h : A ≤ B) (t : ℕ) :
    homHilbert B t ≤ homHilbert A t := by
  rw [homHilbert, homHilbert, map_mkₐ_eq_map_factor h]
  exact Submodule.finrank_map_le _ _
end Nikodym.LowerBound
