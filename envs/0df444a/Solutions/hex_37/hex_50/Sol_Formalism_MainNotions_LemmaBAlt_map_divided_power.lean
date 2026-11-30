-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.map_divided_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:21:08.569135+00:00
-- url     : https://prove2.me/submissions/77f8c8a5-9374-40e1-b8bc-14a5786bad6f

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_5a.hex_fb.Thm_Formalism_MainNotions_LemmaBAlt_divPow_monomial_eq_smul
import Theorems.hex_6f.hex_5d.Thm_Formalism_MainNotions_LemmaBAlt_map_divided_power_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {ι : Type*} [Fintype ι] {n : ℕ}
    (LL : Letters ι) (S : Set ι) (a b : Fin n) (k : ℕ) (G : MvPolynomial (ι × Fin n) R) :
    MvPolynomial.map φ (divPow R LL S a b k G) = divPow R' LL S a b k (MvPolynomial.map φ G) := by
  induction G using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [divPow_monomial_eq_smul, MvPolynomial.map_monomial, divPow_monomial_eq_smul, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.map_C, map_divided_power_monomial, MvPolynomial.smul_eq_C_mul]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
end Formalism.MainNotions.LemmaBAlt
