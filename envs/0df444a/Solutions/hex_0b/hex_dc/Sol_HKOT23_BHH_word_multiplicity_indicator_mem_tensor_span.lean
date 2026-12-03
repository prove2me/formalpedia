-- Prove2me | solution 1 for HKOT23.BHH.word_multiplicity_indicator_mem_tensor_span
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:50.377363+00:00
-- url     : https://prove2.me/submissions/b409d6d7-2edf-4d6f-b3c9-73a9d01b5334

import Definitions.hex_1f.hex_a0.Def_HKOT23Verified_HKOT23SymmetricTensorSpan
import Mathlib
import Theorems.hex_61.hex_ab.Thm_HKOT23_BHH_polynomial_coefficient_mem_eval_span
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH



theorem wordMultiplicity_monomial {K : Type*} [DecidableEq K] {r : ℕ}
    (w : Fin r → K) :
    (MvPolynomial.monomial (wordMultiplicity w) (1:ℂ))=∏ i,MvPolynomial.X (w i) := by
  simpa only [wordMultiplicity,Finset.prod_const_one,MvPolynomial.X] using
    MvPolynomial.monomial_sum_prod Finset.univ (fun i => Finsupp.single (w i) 1)
      (fun _ : Fin r => (1:ℂ))









end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {K : Type*}
    [Fintype K] [DecidableEq K] (r : ℕ) (a : K →₀ ℕ) :
    (fun w : Fin r → K => if HKOT23.BHH.wordMultiplicity w=a then (1:ℂ) else 0) ∈
      Submodule.span ℂ (Set.range (fun x : K → ℂ => fun w : Fin r → K => ∏ i,x (w i))) := by
  classical
  let p := fun w : Fin r → K => MvPolynomial.monomial (HKOT23.BHH.wordMultiplicity w) (1:ℂ)
  have hc : (fun w : Fin r → K => MvPolynomial.coeff a (p w))=
      (fun w => if HKOT23.BHH.wordMultiplicity w=a then (1:ℂ) else 0) := by
    funext w
    simp only [p,MvPolynomial.coeff_monomial,eq_comm]
  have he : (fun x : K → ℂ => fun w : Fin r → K => MvPolynomial.eval x (p w))=
      (fun x : K → ℂ => fun w : Fin r → K => ∏ i,x (w i)) := by
    funext x w
    dsimp only [p]
    rw [HKOT23.BHH.wordMultiplicity_monomial,map_prod]
    simp only [MvPolynomial.eval_X]
  have h := HKOT23.BHH.polynomial_coefficient_mem_eval_span p a
  rwa [hc,he] at h
