-- Prove2me | solution 1 for GreedyUniformity.binomialAverageQ_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:08:51.433013+00:00
-- url     : https://prove2.me/submissions/29f4c5fd-8782-4a9d-a3fc-836337dc9ac4

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    (k : ℕ) (f g : ℕ → ℚ) :
    binomialAverageQ k (fun j => f j - g j) =
      binomialAverageQ k f - binomialAverageQ k g := by
  unfold binomialAverageQ
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring
end GreedyUniformity
