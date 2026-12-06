-- Prove2me | solution 1 for ssc_d1_centered_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:08.674421+00:00
-- url     : https://prove2.me/submissions/2c626b76-cfcf-4248-9ab0-212f5ee5f431

import Definitions.hex_8b.hex_82.Def_SscGridKernel
import Theorems.hex_2b.hex_61.Thm_ssc_d1_shifted_lift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
theorem solution {a : ℕ} (b r t : Ssc.D1.Grid a) :
    (Ssc.D1.centeredGridRep b t : Ssc.D1.Grid a)=t ∧
    (Ssc.D1.kernelPolynomial b r).natDegree ≤ 2*2^a-1 ∧
    (Ssc.D1.kernelPolynomial b r).eval 0 = (if r=b then 1 else 0) ∧
    ∃ P : Polynomial Ssc.D1.dyadicIntegers, P.map Ssc.D1.dyadicIntegers.subtype =
      (Ssc.D1.kernelPolynomial b r).comp (Polynomial.C (Ssc.D1.centeredGridRep b t:ℚ) +
        Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X) := by
  classical
  constructor
  · simp [Ssc.D1.centeredGridRep]
  constructor
  · unfold Ssc.D1.kernelPolynomial
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le ..).trans ?_)
    calc
      _ ≤ (Finset.univ.erase r).sum (fun _ => 1) := Finset.sum_le_sum (fun q _ =>
        Polynomial.natDegree_add_le_of_degree_le (by simp) (by simp))
      _ = _ := by simp [Finset.card_erase_of_mem,ZMod.card,pow_succ,Nat.mul_comm]
  have evaluated : (Ssc.D1.kernelPolynomial b r).eval 0 =
      (Ssc.D1.derivativeAt b:ℚ)⁻¹ * (Finset.univ.erase r).prod (fun q => (b.val:ℚ)-q.val) := by
    simp [Ssc.D1.kernelPolynomial,Polynomial.eval_prod]
  constructor
  · rw [evaluated]
    by_cases eq : r=b
    · subst r
      rw [if_pos rfl]
      have prod : (Finset.univ.erase b).prod (fun q => (b.val:ℚ)-q.val)=(Ssc.D1.derivativeAt b:ℚ) := by
        simp [Ssc.D1.derivativeAt]
      rw [prod]
      apply inv_mul_cancel₀
      exact_mod_cast (show Ssc.D1.derivativeAt b≠0 from by
        apply Finset.prod_ne_zero_iff.mpr
        intro q hq
        have diff := (Finset.mem_erase.mp hq).1
        apply sub_ne_zero.mpr
        have ne : b.val≠q.val := fun he => diff (ZMod.val_injective _ he.symm)
        exact_mod_cast ne)
    · rw [if_neg eq,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm eq,Finset.mem_univ b⟩)
        (sub_self (b.val:ℚ)),mul_zero]
  · obtain ⟨P,hP⟩ := ssc_d1_shifted_lift b (b+t) r
    refine ⟨P,hP.trans ?_⟩
    unfold Ssc.D1.shiftedWeight Ssc.D1.shiftedNumerator Ssc.D1.kernelPolynomial
    simp only [Polynomial.map_prod,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,
      Polynomial.mul_comp,Polynomial.C_comp,Polynomial.prod_comp,Polynomial.add_comp,Polynomial.X_comp]
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    simp only [Int.coe_castRingHom,Ssc.D1.centeredGridRep,Int.cast_sub,Int.cast_natCast,
      Nat.cast_pow,Nat.cast_ofNat,Polynomial.C_sub]
    push_cast
    ring
