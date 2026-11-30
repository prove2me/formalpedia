-- Prove2me | solution 1 for Nikodym.LowerBound.eq_zero_of_support_subset_standard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:46:27.222875+00:00
-- url     : https://prove2.me/submissions/34659c06-3ee6-4ba4-b318-fd501cdc2ffb

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Theorems.hex_9e.hex_0a.Thm_Nikodym_LowerBound_degree_mem_leadingExponents

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution {f : MvPolynomial (Fin d) K}
    (hsupp : ↑f.support ⊆ standardExponents I) (hf : f ∈ I) : f = 0 := by
  by_contra hf0
  exact hsupp (degLex.degree_mem_support hf0) (degree_mem_leadingExponents hf hf0)
end Nikodym.LowerBound
