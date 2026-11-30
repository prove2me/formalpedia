-- Prove2me | solution 1 for Nikodym.LowerBound.eq_zero_of_dvd_pow_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:10:49.527199+00:00
-- url     : https://prove2.me/submissions/d412fe03-36d6-44b2-8bf6-8c29ece257f1

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {ι : Type*} (s : Finset ι) (a : ι → K) (ha : Set.InjOn a s)
    (r : ℕ) {f : Polynomial K} (hdeg : f.natDegree < r * s.card)
    (hdvd : ∀ i ∈ s, (Polynomial.X - Polynomial.C (a i)) ^ r ∣ f) : f = 0 := by
  set p := ∏ i ∈ s, (Polynomial.X - Polynomial.C (a i)) ^ r
  have hp_dvd : p ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd
    intro i hi j hj hij
    exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id (ha.ne hi hj hij)).pow
  have hfactor : ∀ i ∈ s, ((Polynomial.X - Polynomial.C (a i)) ^ r).Monic :=
    fun i _ ↦ (Polynomial.monic_X_sub_C _).pow r
  have hp_deg : p.natDegree = r * s.card := by
    rw [Polynomial.natDegree_prod_of_monic s _ hfactor]
    simp [Finset.sum_const, mul_comm]
  by_contra hf
  have hle : p.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hp_dvd hf
  rw [hp_deg] at hle
  exact (hle.trans_lt hdeg).false
end Nikodym.LowerBound
