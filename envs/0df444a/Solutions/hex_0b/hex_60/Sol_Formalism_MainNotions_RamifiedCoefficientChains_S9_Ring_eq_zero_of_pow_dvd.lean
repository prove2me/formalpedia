-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring.eq_zero_of_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:29.692164+00:00
-- url     : https://prove2.me/submissions/47d02ad9-16da-4bbe-8be3-5e39a3553e7f

import Mathlib
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
open Polynomial
variable {K : Type} [Field K]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
theorem _root_.solution (r : K[X]) (cs : Finset K) (b : ℕ)
    (h : ∀ c ∈ cs, (Polynomial.X - Polynomial.C c) ^ b ∣ r) (hdeg : r.natDegree < cs.card * b) : r = 0 := by
  by_contra hr
  have hprod : (∏ c ∈ cs, (Polynomial.X - Polynomial.C c) ^ b) ∣ r := by
    refine Finset.prod_dvd_of_coprime ?_ h
    intro x _ y _ hxy
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit).pow
  have hdeg' : (∏ c ∈ cs, (Polynomial.X - Polynomial.C c) ^ b).natDegree = cs.card * b := by
    rw [Polynomial.natDegree_prod _ _ (fun c _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c))]
    simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_comm]
  have := Polynomial.natDegree_le_of_dvd hprod hr
  omega
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
