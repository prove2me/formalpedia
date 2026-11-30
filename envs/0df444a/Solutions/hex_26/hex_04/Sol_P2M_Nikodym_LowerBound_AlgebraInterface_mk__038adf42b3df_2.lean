-- Prove2me | solution 2 for P2M_Nikodym_LowerBound_AlgebraInterface_mk__038adf42b3df
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:41:19.202131+00:00
-- url     : https://prove2.me/submissions/574dfb6e-f5dc-44b4-8fd1-0b9153b04760

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_42.hex_ed.Thm_P2M_Nikodym_LowerBound_AlgebraInterface_eq_lineIdeal_of_quotDim_eq_one__8c686075aee9

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.AlgebraInterface
variable (K)
variable {K}
namespace Nikodym.LowerBound.AlgebraInterface
theorem _root_.solution (h1 : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → ∀ t : ℕ,
      hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I))
    (h2 : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → ∀ x : Fin d → K,
      I ≤ pointIdeal x → ∀ r : ℕ, 1 ≤ r → (r + quotDim I - 1).choose (quotDim I) ≤ jetDim I x r)
    (h3 : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → 2 ≤ quotDim I →
      ∀ (g : MvPolynomial (Fin d) K) (T : ℕ), g ∉ I → g.totalDegree ≤ T →
      I ⊔ Ideal.span {g} ≠ ⊤ →
      ∃ S : Finset (Ideal (MvPolynomial (Fin d) K)),
        (∀ J ∈ S, J.IsPrime) ∧ (∀ J ∈ S, I ⊔ Ideal.span {g} ≤ J) ∧
        (∀ J ∈ S, quotDim J + 1 = quotDim I) ∧ (∀ J ∈ S, 0 < degree J) ∧
        (∑ J ∈ S, degree J) ≤ T * degree I ∧
        (∀ Q : Ideal (MvPolynomial (Fin d) K), Q.IsPrime → I ⊔ Ideal.span {g} ≤ Q →
          ∃ J ∈ S, J ≤ Q)) :
    AlgebraInterface K d :=
  ⟨h1, h2, h3, eq_lineIdeal_of_quotDim_eq_one' K⟩
end Nikodym.LowerBound.AlgebraInterface
