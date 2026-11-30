-- Prove2me | Definitions.hex_0a.hex_1f.Def_HKOT23Verified_HKOT23MomentRepresentationNorm
-- name    : HKOT23Verified_HKOT23MomentRepresentationNorm
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-29T23:22:56.679983+00:00
-- url     : https://prove2.me/theorems/0a1f3e3d-12b8-5a31-927b-e803961d40ba
-- title:
--   Identity tensor moments for the unitary representation
-- statement:
--   This bundle contains the proved identity that every tensor power of the identity matrix is the identity on the corresponding word space. It is embedded as definition material because constructing the moment representation as a monoid homomorphism requires the identity-preservation proof. It makes no mixing or gap claim.
-- source:
--   Auxiliary formalization for HKOT23 Appendix C, Eqs. (110)–(111), and BHH16 Definition 1 and Eq. (3): https://arxiv.org/pdf/2302.14066v2 and https://arxiv.org/pdf/1208.0692v4. Finite-support and rounding assertions are derived supporting lemmas; they do not assert the BHH16 gap theorem.

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)



theorem tensorPower_one (d r : ℕ) : tensorPower (1:Matrix (Fin d) (Fin d) ℂ) r=1 := by
  classical
  ext i j
  by_cases hij : i=j
  · subst j
    simp [tensorPower,Matrix.one_apply]
  · have hne : ∃ q, i q ≠ j q := by
      by_contra! h
      exact hij (funext h)
    obtain ⟨q,hq⟩ := hne
    have hz : (∏ a : Fin r, (1:Matrix (Fin d) (Fin d) ℂ) (i a) (j a))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ q) (by simp [Matrix.one_apply,hq])
    simpa only [tensorPower,Matrix.one_apply,hij,ite_false] using hz



end HKOT23.GKKT

namespace HKOT23





end HKOT23

end


