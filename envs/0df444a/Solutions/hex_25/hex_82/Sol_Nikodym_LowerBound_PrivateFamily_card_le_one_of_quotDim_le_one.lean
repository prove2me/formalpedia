-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.card_le_one_of_quotDim_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:07:08.144784+00:00
-- url     : https://prove2.me/submissions/8fe8c051-cda4-4eb9-b464-4c9501199576

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
import Theorems.hex_c7.hex_29.Thm_Nikodym_LowerBound_PrivateFamily_eq_lineIdeal_of_quotDim_le_one
import Theorems.hex_01.hex_44.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_injective


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Nikodym.LowerBound.PrivateFamily
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [Algebra F K] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime]
    (hdim : quotDim I ≤ 1) (hI : ∀ e, I ≤ P.lineIdeal (K := K) e) : Fintype.card E ≤ 1 :=
  Fintype.card_le_one_iff.mpr fun e f ↦ P.lineIdeal_injective (K := K) <|
    (P.eq_lineIdeal_of_quotDim_le_one hdim e (hI e)).symm.trans
      (P.eq_lineIdeal_of_quotDim_le_one hdim f (hI f))
end Nikodym.LowerBound.PrivateFamily
