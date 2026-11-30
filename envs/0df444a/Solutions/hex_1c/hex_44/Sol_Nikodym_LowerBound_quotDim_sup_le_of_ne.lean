-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_sup_le_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:36:55.448257+00:00
-- url     : https://prove2.me/submissions/4a94e393-45b6-4e46-817c-c4ae91771bdd

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Theorems.hex_7f.hex_aa.Thm_Nikodym_LowerBound_quotDim_le_of_le_of_le
import Theorems.hex_cd.hex_30.Thm_Nikodym_LowerBound_quotDim_le_of_forall_isPrime
import Theorems.hex_70.hex_52.Thm_Nikodym_LowerBound_quotDim_top


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {Q Q' : Ideal (MvPolynomial (Fin N) K)} [Q.IsPrime] [Q'.IsPrime]
    {k : ℕ} (hQ : quotDim Q = k) (hQ' : quotDim Q' = k) (hne : Q ≠ Q') :
    quotDim (Q ⊔ Q') ≤ k - 1 := by
  by_cases htop : Q ⊔ Q' = ⊤
  · rw [htop, quotDim_top]
    exact Nat.zero_le _
  · refine quotDim_le_of_forall_isPrime (fun q hq hle ↦ ?_) htop
    haveI := hq
    exact quotDim_le_of_le_of_le hQ hQ' hne (le_sup_left.trans hle) (le_sup_right.trans hle)
end Nikodym.LowerBound
