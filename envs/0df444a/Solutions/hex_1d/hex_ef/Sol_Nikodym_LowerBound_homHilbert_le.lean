-- Prove2me | solution 1 for Nikodym.LowerBound.homHilbert_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:00.63713+00:00
-- url     : https://prove2.me/submissions/0ecbc374-4376-4787-a26d-de6f212cf0fa

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable [Finite σ]
namespace Nikodym.LowerBound
theorem _root_.solution (J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    homHilbert J t ≤ finrank K (homogeneousSubmodule σ K t) :=
  Submodule.finrank_map_le _ _
end Nikodym.LowerBound
