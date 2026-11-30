-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:30:42.332705+00:00
-- url     : https://prove2.me/submissions/5647474f-b04b-48c2-9b05-620e3bcf3b48

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Theorems.hex_db.hex_de.Thm_Nikodym_LowerBound_mk_bot_injective
import Theorems.hex_cd.hex_50.Thm_Nikodym_LowerBound_finrank_restrictTotalDegree


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (t : ℕ) :
    hilbert (⊥ : Ideal (MvPolynomial (Fin d) K)) t = (t + d).choose d := by
  rw [← finrank_restrictTotalDegree (K := K) (d := d) t]
  exact (Submodule.equivMapOfInjective _ mk_bot_injective _).finrank_eq.symm
end Nikodym.LowerBound
