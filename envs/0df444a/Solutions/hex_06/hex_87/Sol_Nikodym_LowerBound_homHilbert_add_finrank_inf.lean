-- Prove2me | solution 1 for Nikodym.LowerBound.homHilbert_add_finrank_inf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:55:58.656535+00:00
-- url     : https://prove2.me/submissions/78023351-3712-4e74-a6f3-b9cba40092a6

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_8f.hex_d3.Thm_P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_inf_1e53a91fc8d5

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable [Finite σ]
namespace Nikodym.LowerBound
theorem _root_.solution (J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    homHilbert J t + finrank K ↥(J.restrictScalars K ⊓ homogeneousSubmodule σ K t) =
      finrank K (homogeneousSubmodule σ K t) :=
  finrank_map_mkₐ_add_finrank_inf J _
end Nikodym.LowerBound
