-- Prove2me | solution 1 for Nikodym.LowerBound.jetDim_eq_jetDim_comap_translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:55:52.962521+00:00
-- url     : https://prove2.me/submissions/4da6d8fe-1975-4553-91af-c160671ec1e3

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (r : ℕ) :
    jetDim I x r =
      jetDim (I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K)) 0 r := by
  set I' := I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K)
  have h : I' ⊔ idealOfVars (Fin d) K ^ r = jetIdeal I' 0 r := by
    rw [jetIdeal, pointIdeal_zero]
  rw [jetDim, jetDim, ← (jetSpaceEquivOrigin I x r).toLinearEquiv.finrank_eq]
  exact (Ideal.quotientEquivAlgOfEq K h).toLinearEquiv.finrank_eq
end Nikodym.LowerBound
