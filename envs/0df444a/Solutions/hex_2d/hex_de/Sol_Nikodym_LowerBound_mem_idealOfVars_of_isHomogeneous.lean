-- Prove2me | solution 1 for Nikodym.LowerBound.mem_idealOfVars_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:04.183416+00:00
-- url     : https://prove2.me/submissions/ef5b4174-b7d4-4161-b888-7e5ea775b54d

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_ab.hex_7d.Thm_Nikodym_LowerBound_degree_eq_of_isHomogeneous

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {F : MvPolynomial σ K} {t : ℕ} (hF : F.IsHomogeneous t)
    (ht : 1 ≤ t) : F ∈ idealOfVars σ K := by
  rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff]
  intro d hd
  rw [degree_eq_of_isHomogeneous hF hd]
  exact ht
end Nikodym.LowerBound
