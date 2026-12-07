-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_amplification_odd_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T09:21:23.677634+00:00
-- url     : https://prove2.me/submissions/24eb3b36-428f-4f47-98c5-16ead48e1fa2

import Mathlib
import Definitions.hex_d5.hex_1c.Def_QAlgorithms_Defs_Hamiltonian
import Theorems.hex_01.hex_66.Thm_QuantumLTF_Membership_Supplement_qht_amplification_integral_bound
open MeasureTheory Polynomial QAlgorithms QuantumLTF.Membership.Supplement
set_option autoImplicit false
set_option maxHeartbeats 850000

private noncomputable def a (m j : ℕ) : ℝ := (-1)^j*(m.choose j:ℝ)/(2*(j:ℝ)+1)
private noncomputable def P (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (m+1), C (a m j)*X^(2*j+1)

private theorem P_deriv (m : ℕ) : (P m).derivative = (1-X^2)^m := by
  unfold P
  rw [derivative_sum,show (1-(X:ℝ[X])^2)^m = (-(X:ℝ[X])^2+1)^m by ring,add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [derivative_C_mul,derivative_X_pow]
  simp only [one_pow,mul_one,Nat.add_sub_cancel]
  rw [← mul_assoc,← C_mul]
  push_cast
  have he : a m j * (2*(j:ℝ)+1) = (-1)^j*(m.choose j:ℝ) := by
    unfold a
    field_simp
  rw [he,C_mul,map_pow,map_neg,map_one]
  rw [show -(X:ℝ[X])^2 = (-1)*(X:ℝ[X])^2 by ring, mul_pow, ← pow_mul]
  have hcast : (↑(m.choose j):ℝ[X]) = C (m.choose j:ℝ) := by simp
  rw [hcast]
  ring

private theorem P_at_zero (m : ℕ) : (P m).eval 0 = 0 := by
  simp [P,eval_finsetSum]

private theorem P_eval (m : ℕ) (x : ℝ) :
    (P m).eval x = ∫ t in (0:ℝ)..x, (1-t^2)^m := by
  have H (t : ℝ) : HasDerivAt (fun t => (P m).eval t) ((1-t^2)^m) t := by
    have H := (P m).hasDerivAt t
    rw [P_deriv] at H
    simpa using H
  have hcont : Continuous (fun t : ℝ => (1-t^2)^m) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t) (hcont.intervalIntegrable _ _),
    P_at_zero,sub_zero]

private theorem scaled_degree (m : ℕ) (A : ℝ) (hA : A ≠ 0) :
    (C A⁻¹ * P m).natDegree = 2*m+1 := by
  unfold P
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,← C_mul]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)
  · rw [finsetSum_coeff,Finset.sum_eq_single m]
    · rw [C_mul_X_pow_eq_monomial,coeff_monomial,if_pos rfl]
      have h : a m m ≠ 0 := by
        unfold a
        simp [Nat.choose_self]
        positivity
      exact mul_ne_zero (inv_ne_zero hA) h
    · intro j _ hj
      rw [C_mul_X_pow_eq_monomial,coeff_monomial,if_neg (by omega)]
    · simp

private theorem scaled_parity (m : ℕ) (A : ℝ) :
    HasParity ((C A⁻¹ * P m).map Complex.ofRealHom) (2*m+1) := by
  unfold P HasParity
  rw [Finset.mul_sum]
  let e (j : ℕ) : ℝ[X] := C (A⁻¹*a m j)*X^(2*j+1)
  have he (j : ℕ) : C A⁻¹*(C (a m j)*X^(2*j+1)) = e j := by
    rw [← mul_assoc,← C_mul]
  simp_rw [he]
  change ((Polynomial.mapRingHom Complex.ofRealHom) (∑ j ∈ Finset.range (m+1), e j)).comp (-X) = _
  have H := map_sum (Polynomial.mapRingHom Complex.ofRealHom) e (Finset.range (m+1))
  change ((Polynomial.mapRingHom Complex.ofRealHom) (∑ j ∈ Finset.range (m+1), e j)).comp (-X) =
    (-1:ℂ)^(2*m+1) • (Polynomial.mapRingHom Complex.ofRealHom) (∑ j ∈ Finset.range (m+1), e j)
  rw [H]
  rw [show (-1:ℂ)^(2*m+1) = -1 by rw [pow_add,pow_mul]; norm_num]
  change Polynomial.compRingHom (-X) (∑ j ∈ Finset.range (m+1),
     Polynomial.mapRingHom Complex.ofRealHom (e j)) =
      (-1:ℂ) • (∑ j ∈ Finset.range (m+1), Polynomial.mapRingHom Complex.ofRealHom (e j))
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ((e j).map Complex.ofRealHom).comp (-X) = (-1:ℂ) • (e j).map Complex.ofRealHom
  simp [e, pow_add, pow_mul, neg_pow, Polynomial.mul_comp, Polynomial.pow_comp, Algebra.smul_def]

theorem solution (m : ℕ) :
    ∃ p : ℝ[X], p.natDegree = 2*m+1 ∧ HasParity (p.map Complex.ofRealHom) (2*m+1) ∧
      (∀ x ∈ Set.Icc (-1:ℝ) 1, |p.eval x| ≤ 1) ∧
      (∀ {b x : ℝ}, 0 < b → b ≤ x → x ≤ 1 →
        1-p.eval x ≤ (2/b)*((1-b^2)/(1-b^2/4))^m) := by
  let A := ∫ t in (0:ℝ)..1, (1-t^2)^m
  have hA : 0 < A :=
    (qht_amplification_integral_bound m (show (0:ℝ)<1 by norm_num) le_rfl le_rfl).1
  let p := C A⁻¹ * P m
  have he (x : ℝ) : p.eval x = (∫ t in (0:ℝ)..x, (1-t^2)^m)/A := by
    simp [p,P_eval,div_eq_mul_inv,mul_comm]
  have hn := scaled_parity m A
  refine ⟨p,scaled_degree m A hA.ne',hn,?_,?_⟩
  · intro x hx
    have nonneg_bound (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : |p.eval y| ≤ 1 := by
      by_cases hy : y = 0
      · simp [hy,he]
      · have hb := qht_amplification_integral_bound m (lt_of_le_of_ne hy0 (Ne.symm hy)) le_rfl hy1
        rw [he,abs_of_nonneg hb.2.1]
        exact hb.2.2.1
    by_cases h : 0 ≤ x
    · exact nonneg_bound x h hx.2
    · have hodd : p.eval (-x) = -p.eval x := by
        change (p.map Complex.ofRealHom).comp (-X) = _ at hn
        have E := congrArg (fun q : ℂ[X] => q.eval (x:ℂ)) hn
        rw [show (-1:ℂ)^(2*m+1) = -1 by rw [pow_add,pow_mul]; norm_num] at E
        apply Complex.ofReal_injective
        calc
          (↑(p.eval (-x)):ℂ) = (p.map Complex.ofRealHom).eval (-(x:ℂ)) := by
            simpa using (Polynomial.eval_map_apply (p := p) Complex.ofRealHom (-x)).symm
          _ = -(p.map Complex.ofRealHom).eval (x:ℂ) := by
            simpa only [eval_comp,eval_neg,eval_X,eval_smul,neg_one_smul] using E
          _ = ↑(-p.eval x) := by
            rw [Complex.ofReal_neg]
            congr 1
            exact Polynomial.eval_map_apply (p := p) Complex.ofRealHom x
      simpa [hodd] using nonneg_bound (-x) (by linarith) (by linarith [hx.1])
  · intro b x hb hbx hx
    rw [he]
    exact (qht_amplification_integral_bound m hb hbx hx).2.2.2
