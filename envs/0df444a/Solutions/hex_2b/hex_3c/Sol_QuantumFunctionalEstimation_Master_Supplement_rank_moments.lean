-- Prove2me | solution 1 for QuantumFunctionalEstimation.Master.Supplement.rank_moments
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T03:41:56.302766+00:00
-- url     : https://prove2.me/submissions/247841f5-c89a-43f1-9f43-eacd35e1ed80

import Mathlib
import Definitions.hex_4e.hex_d5.Def_QuantumFunctionalEstimation_Master_Supplement_Approximation

section
namespace AgnGaussTomo.Supplement

private lemma one_sided_moment_tail (k : ℕ) :
    ∑ i ∈ Finset.range k, 1 / (2 + 100 * ((i : ℝ) + 1)^2) ≤ 1/50 := by
  let g (i : ℕ) := 1 / (50 * ((i : ℝ) + 1))
  calc
    _ ≤ ∑ i ∈ Finset.range k, (g i - g (i + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp [g]
      push_cast
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      calc
        _ ≤ 1 / (50 * ((i:ℝ) + 1) * (i + 1 + 1)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (i:ℝ)])
        _ = _ := by field_simp; ring
    _ = g 0 - g k := Finset.sum_range_sub' g k
    _ ≤ _ := by
      have hk : 0 ≤ g k := by dsimp [g]; positivity
      norm_num [g] at *
      linarith

private lemma centered_moment_tail (k : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j, j ≠ k → f j ≤ 1 / (2 + 100 * ((j : ℝ) - (k : ℝ))^2)) :
    ∑ j ∈ Finset.range (2*k+1), f j ≤ f k + 1/25 := by
  let b (i : ℕ) := 1 / (2 + 100 * ((i : ℝ) + 1)^2)
  have hb : ∑ i ∈ Finset.range k, b i ≤ 1/50 := one_sided_moment_tail k
  have left : ∑ j ∈ Finset.range k, f j ≤ ∑ i ∈ Finset.range k, b i := by
    rw [← Finset.sum_range_reflect f k]
    apply Finset.sum_le_sum
    intro i hi
    have hik := Finset.mem_range.mp hi
    have hs : k-1-i = k-(i+1) := by omega
    rw [hs]
    have h := hf (k-(i+1)) (by omega)
    rw [Nat.cast_sub (by omega : i+1 ≤ k), Nat.cast_add, Nat.cast_one] at h
    rw [show ((k:ℝ) - (i+1) - k)^2 = ((i:ℝ)+1)^2 by ring] at h
    exact h
  have right : ∑ j ∈ Finset.range k, f (k+1+j) ≤ ∑ i ∈ Finset.range k, b i := by
    apply Finset.sum_le_sum
    intro i _
    have h := hf (k+1+i) (by omega)
    push_cast at h
    rw [show ((k:ℝ)+1+i-k)^2 = ((i:ℝ)+1)^2 by ring] at h
    exact h
  rw [show 2*k+1=(k+1)+k by omega, Finset.sum_range_add, Finset.sum_range_succ]
  linarith

theorem moment_tail_bounds_strong (k : ℕ) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (hwk : w k=1) :
    let x (j : ℕ) := 3+100*((j:ℝ)-(k:ℝ))^2
    7/25 ≤ ∑ j ∈ Finset.range (2*k+1), w j / x j ∧
      (∑ j ∈ Finset.range (2*k+1), |w j| / (x j-1)) ≤ 1 := by
  dsimp only
  constructor
  · have h := centered_moment_tail k (fun j => -(w j / (3+100*((j:ℝ)-(k:ℝ))^2))) (by
      intro j _
      rw [← neg_div]
      calc
        _ ≤ 1 / (3+100*((j:ℝ)-(k:ℝ))^2) :=
          div_le_div_of_nonneg_right ((neg_le_abs (w j)).trans (hw j)) (by positivity)
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith))
    rw [Finset.sum_neg_distrib, hwk] at h
    norm_num at h
    linarith
  · have h := centered_moment_tail k (fun j => |w j| / (3+100*((j:ℝ)-(k:ℝ))^2-1)) (by
      intro j _
      rw [show 3+100*((j:ℝ)-(k:ℝ))^2-1 = 2+100*((j:ℝ)-(k:ℝ))^2 by ring]
      exact div_le_div_of_nonneg_right (hw j) (by positivity))
    rw [hwk] at h
    norm_num at h
    linarith

theorem moment_tail_bounds (k : ℕ) (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (hwk : w k=1) :
    let x (j : ℕ) := 3+100*((j:ℝ)-(k:ℝ))^2
    1/4 ≤ ∑ j ∈ Finset.range (2*k+1), w j / x j ∧
      (∑ j ∈ Finset.range (2*k+1), |w j| / (x j-1)) ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := moment_tail_bounds_strong k w hw hwk
  exact ⟨le_trans (by norm_num : (1/4:ℝ) ≤ 7/25) h₁,h₂⟩

end AgnGaussTomo.Supplement
end

section
open MeasureTheory
open scoped ENNReal

namespace AgnGaussTomo.Supplement

/-- Turn a pair of finite atomic laws into probability measures with matching moments. -/
theorem atomic_pair {ι : Type*} [Fintype ι] (y p q : ι → ℝ) (B : ℝ) (k : ℕ)
    (hn : ∀ i, 0 ≤ p i ∧ 0 ≤ q i) (hp : (∑ i, p i) = 1) (hq : (∑ i, q i) = 1)
    (hpmean : (∑ i, p i * y i) = 1) (hqmean : (∑ i, q i * y i) = 1)
    (hm : ∀ t ≤ k, (∑ i, p i * y i ^ t) = ∑ i, q i * y i ^ t)
    (hs : ∀ i, y i ∈ ({0} : Set ℝ) ∪ Set.Icc 1 B)
    (hgap : 1/4 ≤ ∑ i, if y i = 0 then p i - q i else 0) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ (({0} : Set ℝ) ∪ Set.Icc 1 B)ᶜ = 0 ∧ ν (({0} : Set ℝ) ∪ Set.Icc 1 B)ᶜ = 0 ∧
      (∫ x, x ∂μ) = 1 ∧ (∫ x, x ∂ν) = 1 ∧
      (∀ t ≤ k, (∫ x, x ^ t ∂μ) = ∫ x, x ^ t ∂ν) ∧ 1/4 ≤ μ.real {0} - ν.real {0} := by
  classical
  let law (w : ι → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (y i)
  have hp0 (i : ι) := (hn i).1
  have hq0 (i : ι) := (hn i).2
  have eval (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Set ℝ) (hsm : MeasurableSet s) :
      law w s = ENNReal.ofReal (∑ i, if y i ∈ s then w i else 0) := by
    have ha (i : ι) : 0 ≤ (if y i ∈ s then w i else 0) := by split <;> simp_all
    dsimp only [law]
    rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : y i ∈ s <;> simp [Measure.smul_apply, Measure.dirac_apply' _ hsm,
      hi]
  have prob (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : IsProbabilityMeasure (law w) := by
    constructor
    simp [eval w hw _ MeasurableSet.univ,hw1]
  have outside (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : law w (({0} : Set ℝ) ∪ Set.Icc 1 B)ᶜ = 0 := by
    rw [eval w hw _ ((measurableSet_singleton 0).union measurableSet_Icc).compl]
    simp only [Set.mem_compl_iff, hs, not_true_eq_false, if_false, Finset.sum_const_zero, ENNReal.ofReal_zero]
  have integ (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) :
      (∫ x, f x ∂law w) = ∑ i, w i * f (y i) := by
    dsimp [law]
    rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp [ENNReal.toReal_ofReal,hw]
  have zero (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
      (law w).real {0} = ∑ i, if y i = 0 then w i else 0 := by
    rw [measureReal_def, eval w hw _ (measurableSet_singleton 0)]
    simp only [Set.mem_singleton_iff]
    apply ENNReal.toReal_ofReal
    apply Finset.sum_nonneg
    intro i _
    split <;> simp_all
  refine ⟨law p,law q,prob p hp0 hp,prob q hq0 hq,outside p hp0,outside q hq0,
    (integ p hp0 id).trans hpmean,(integ q hq0 id).trans hqmean,?_,?_⟩
  · intro t ht
    rw [integ p hp0 (fun x => x ^ t),integ q hq0 (fun x => x ^ t),hm t ht]
  · rw [zero p hp0,zero q hq0,← Finset.sum_sub_distrib]
    convert hgap using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : y i = 0 <;> simp [h]

end AgnGaussTomo.Supplement
end

section
open Finset Polynomial
namespace AgnGaussTomo.Supplement.MomentMatch
noncomputable section

private def weight (k j : ℕ) : ℝ :=
  ((-1:ℝ)^k / k.centralBinom) * ((-1:ℝ)^(2*k-j) * (2*k).choose j)

private lemma weight_center (k : ℕ) : weight k k = 1 := by
  have h : (0:ℝ) < k.centralBinom := by exact_mod_cast k.centralBinom_pos
  rw [weight, show 2*k-k=k by omega, ← Nat.centralBinom_eq_two_mul_choose]
  field_simp
  rcases neg_one_pow_eq_or ℝ k with hs|hs <;> rw [hs] <;> norm_num

private lemma abs_weight (k j : ℕ) : |weight k j| ≤ 1 := by
  have h : (0:ℝ) < k.centralBinom := by exact_mod_cast k.centralBinom_pos
  simp only [weight,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),one_mul]
  rw [one_div_mul_eq_div, div_le_one h]
  exact_mod_cast Nat.choose_le_centralBinom j k

private def node (k j : ℕ) : ℝ := 3+100*((j:ℝ)-(k:ℝ))^2

private lemma annihilate (k t : ℕ) (ht : t < k) :
    ∑ j ∈ range (2*k+1), weight k j * node k j ^ t = 0 := by
  let Q : ℝ[X] := C 3 + C 100 * (X-C (k:ℝ))^2
  have hQ : Q.natDegree ≤ 2 := by dsimp [Q]; compute_degree
  have hd : (Q^t).natDegree < 2*k :=
    (natDegree_pow_le.trans (Nat.mul_le_mul_left t hQ)).trans_lt (by omega)
  have h := congrFun (f := (fwdDiff (1:ℝ))^[2*k] (Q^t).eval)
    (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply, zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,nsmul_eq_mul,mul_one,zero_add,eval_pow,Q,eval_add,eval_C,eval_mul,
    eval_sub,eval_X] at h
  calc _ = ((-1:ℝ)^k / k.centralBinom) * (∑ j ∈ range (2*k+1),
        ((-1:ℝ)^(2*k-j) * (2*k).choose j) * (3+100*((j:ℝ)-(k:ℝ))^2)^t) := by
          simp only [weight,node,Finset.mul_sum,mul_assoc]
       _ = 0 := by rw [h, mul_zero]

/-- Complete the positive and negative parts of a signed sum to mean-one
probability laws by adding atoms at zero and one. -/
private lemma complete_laws {ι : Type} [Fintype ι] (x w : ι → ℝ)
    (hx : ∀ j, 1 < x j) (hsize : (∑ j, |w j|/(x j-1)) ≤ 1)
    (k : ℕ) (hmom : ∀ t < k, ∑ j, w j * x j^t = 0)
    (hgap : 1/4 ≤ ∑ j, w j / x j) :
    let y : Option (Option ι) → ℝ := fun t => t.elim 0 (fun u => u.elim 1 x)
    ∃ p q : Option (Option ι) → ℝ,
      (∀ i, 0 ≤ p i ∧ 0 ≤ q i) ∧ (∑ i, p i)=1 ∧ (∑ i, q i)=1 ∧
      (∑ i, p i * y i)=1 ∧ (∑ i, q i * y i)=1 ∧
      (∀ t ≤ k+1, ∑ i, p i*y i^t = ∑ i, q i*y i^t) ∧ 1/4 ≤ p none - q none := by
  classical
  dsimp only
  let R (v : ι → ℝ) (j : ι) := v j / (x j*(x j-1))
  let A (v : ι → ℝ) := ∑ j, v j / x j
  let H (v : ι → ℝ) := ∑ j, v j / (x j-1)
  let law (v : ι → ℝ) (i : Option (Option ι)) := i.elim (A v) (fun u => u.elim (1-H v) (R v))
  let y (i : Option (Option ι)) := i.elim (0:ℝ) (fun u => u.elim 1 x)
  have spec (v : ι → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ |w j|) :
      (∀ i, 0 ≤ law v i) ∧ (∑ i, law v i)=1 ∧ (∑ i, law v i*y i)=1 := by
    have hH : H v ≤ 1 := le_trans (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
      (hv j).2 (by linarith only [hx j] : 0 ≤ x j-1)) hsize
    have hx0 (j : ι) : 0 < x j := by linarith only [hx j]
    have hx1 (j : ι) : 0 < x j - 1 := sub_pos.mpr (hx j)
    refine ⟨?_,?_,?_⟩
    · rintro (_|(_|j))
      · exact Finset.sum_nonneg fun j _ => div_nonneg (hv j).1 (hx0 j).le
      · exact sub_nonneg.mpr hH
      · exact div_nonneg (hv j).1 (mul_nonneg (hx0 j).le (hx1 j).le)
    · simp only [Fintype.sum_option,law,Option.elim_none,Option.elim_some,A,H,R]
      have he : ∑ j, v j / x j + ∑ j, v j / (x j * (x j-1)) = ∑ j, v j/(x j-1) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
        field_simp [(hx0 j).ne',(hx1 j).ne']; ring
      linarith
    · simp only [Fintype.sum_option,law,y,Option.elim_none,Option.elim_some,A,H,R,mul_zero,zero_add,mul_one]
      have he : ∑ j, v j / (x j * (x j-1)) * x j = ∑ j, v j/(x j-1) := by
        apply Finset.sum_congr rfl; intro j _; field_simp [(hx0 j).ne',(hx1 j).ne']
      linarith
  let u (j : ι) := max (w j) 0
  let v (j : ι) := max (-w j) 0
  have hu := spec u (fun j => ⟨le_max_right ..,max_le (le_abs_self _) (abs_nonneg _)⟩)
  have hv := spec v (fun j => ⟨le_max_right ..,max_le (neg_le_abs _) (abs_nonneg _)⟩)
  have hdiff (j : ι) : u j - v j = w j := by dsimp [u,v]; grind
  refine ⟨law u,law v,fun i => ⟨hu.1 i,hv.1 i⟩,hu.2.1,hv.2.1,hu.2.2,hv.2.2,?_,?_⟩
  · intro t ht
    induction t with
    | zero => simp [hu.2.1,hv.2.1]
    | succ t ih =>
      rcases t with _|t
      · simpa only [y,Nat.zero_add,pow_one] using hu.2.2.trans hv.2.2.symm
      · have step (a : ι → ℝ) :
            (∑ i, law a i*y i^(t+2)) - (∑ i, law a i*y i^(t+1)) = ∑ j, a j*x j^t := by
          simp only [Fintype.sum_option,law,y,Option.elim_none,Option.elim_some,zero_pow (by omega : t+2 ≠ 0),
            zero_pow (by omega : t+1 ≠ 0),one_pow,mul_zero,mul_one,zero_add]
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          dsimp [R]
          have hx0 : 0 < x j := by linarith only [hx j]
          have hx1 : 0 < x j-1 := sub_pos.mpr (hx j)
          rw [pow_succ,pow_succ]; field_simp [hx0.ne',hx1.ne']
        have he : (∑ j, u j*x j^t) - (∑ j, v j*x j^t) = 0 := by
          rw [← Finset.sum_sub_distrib]
          simpa only [← sub_mul,hdiff] using hmom t (by omega)
        change (∑ i, law u i*y i^(t+2)) = ∑ i, law v i*y i^(t+2)
        linarith only [step u,step v,he,ih (by omega)]
  · change 1/4 ≤ (∑ j, u j / x j) - ∑ j, v j / x j
    rw [← Finset.sum_sub_distrib]
    simpa only [← sub_div,hdiff] using hgap

theorem finite_matched_laws (k : ℕ) :
    ∃ (y p q : Option (Option (Fin (2*k+1))) → ℝ),
      (∀ i, y i ∈ ({0} : Set ℝ) ∪ Set.Icc 1 (3+100*(k:ℝ)^2)) ∧
      (∀ i, 0 ≤ p i ∧ 0 ≤ q i) ∧ (∑ i, p i)=1 ∧ (∑ i, q i)=1 ∧
      (∑ i, p i * y i)=1 ∧ (∑ i, q i * y i)=1 ∧
      (∀ t ≤ k+1, ∑ i, p i*y i^t = ∑ i, q i*y i^t) ∧
      (1/4 ≤ ∑ i, if y i=0 then p i-q i else 0) ∧
      ∀ i, y i=0 ∨ y i=1 ∨ ∃ j ≤ k, y i = 3+100*(j:ℝ)^2 := by
  classical
  let x (j : Fin (2*k+1)) := node k j
  let w (j : Fin (2*k+1)) := weight k j
  let y (i : Option (Option (Fin (2*k+1)))) := i.elim (0:ℝ) (fun u => u.elim 1 x)
  have hx (j : Fin (2*k+1)) : 1 < x j := by dsimp [x,node]; linarith [sq_nonneg ((j:ℝ)-k)]
  obtain ⟨hgap,hsize⟩ := moment_tail_bounds k (weight k) (abs_weight k) (weight_center k)
  obtain ⟨p,q,hpq,hp,hq,mp,mq,mom,gap⟩ := complete_laws x w hx
    (by rw [← Fin.sum_univ_eq_sum_range] at hsize; exact hsize)
    k (fun t ht => by have h := annihilate k t ht; rw [← Fin.sum_univ_eq_sum_range] at h; exact h)
    (by rw [← Fin.sum_univ_eq_sum_range] at hgap; exact hgap)
  refine ⟨y,p,q,?_,hpq,hp,hq,mp,mq,mom,?_,?_⟩
  · rintro (_|(_|j))
    · exact Or.inl rfl
    · exact Or.inr ⟨le_rfl,by change 1 ≤ 3+100*(k:ℝ)^2; nlinarith only [sq_nonneg (k:ℝ)]⟩
    · refine Or.inr ⟨(hx j).le,?_⟩
      have hj : (j.val:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (by omega : j.val ≤ 2*k)
      have hjs : ((j.val:ℝ) - k)^2 ≤ (k:ℝ)^2 := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) (sub_nonneg.mpr hj)]
      change 3+100*((j.val:ℝ)-k)^2 ≤ _
      linarith only [hjs]
  · have hn (j : Fin (2*k+1)) : x j ≠ 0 := by linarith only [hx j]
    simpa only [Fintype.sum_option,y,Option.elim_none,Option.elim_some,if_true,
      one_ne_zero,hn,if_false,Finset.sum_const_zero,add_zero] using gap

  · rintro (_|(_|j))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      by_cases h : k ≤ j.val
      · refine ⟨j.val-k, by omega, ?_⟩
        change 3+100*((j.val:ℝ)-k)^2 = _
        rw [Nat.cast_sub h]
      · refine ⟨k-j.val,by omega,?_⟩
        change 3+100*((j.val:ℝ)-k)^2 = _
        rw [Nat.cast_sub (by omega : j.val ≤ k)]; ring

open MeasureTheory

/-- The moment-matching probability laws of Lemma 5.7, including the first
moment case and an explicit quadratic support bound. -/
theorem _root_.AgnGaussTomo.Supplement.mean_one_matched_measures (K : ℕ) (hK : 1 ≤ K) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ (({0} : Set ℝ) ∪ Set.Icc 1 (100*(K:ℝ)^2))ᶜ = 0 ∧
      ν (({0} : Set ℝ) ∪ Set.Icc 1 (100*(K:ℝ)^2))ᶜ = 0 ∧
      (∫ x, x ∂μ) = 1 ∧ (∫ x, x ∂ν) = 1 ∧
      (∀ t ≤ K, (∫ x, x ^ t ∂μ) = ∫ x, x ^ t ∂ν) ∧ 1/4 ≤ μ.real {0} - ν.real {0} := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  obtain ⟨y,p,q,hy,hpq,hp,hq,hpm,hqm,hm,hgap,_⟩ := finite_matched_laws k
  apply atomic_pair y p q _ _ hpq hp hq hpm hqm hm _ hgap
  intro i
  rcases hy i with z|z
  · exact Or.inl z
  · refine Or.inr ⟨z.1,z.2.trans ?_⟩
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]

end
end AgnGaussTomo.Supplement.MomentMatch
end

section
open MeasureTheory QuantumFunctionalEstimation.Master.Supplement

namespace AgnGaussTomo.Supplement

/-- Express the finite-law construction using the rank moment theorem's probability measures. -/
theorem rank_moment_interface (K : ℕ) (hK : 1 ≤ K) :
    ∃ μ₀ μ₁ : ProbabilityMeasure ℝ,
    MatchingOn K ({0} ∪ Set.Icc 1 (100 * (K : ℝ)^2)) 1 μ₀ μ₁ ∧
    1 / 4 ≤ positiveMass μ₁ - positiveMass μ₀ := by
  obtain ⟨μ,ν,mp,np,ms,ns,hm,hn,he,hgap⟩ := mean_one_matched_measures K hK
  let _ : IsProbabilityMeasure μ := mp
  let _ : IsProbabilityMeasure ν := np
  let s : Set ℝ := {0} ∪ Set.Icc 1 (100 * (K : ℝ)^2)
  have mc : IsCompact s := isCompact_singleton.union isCompact_Icc
  have ma : ∀ᵐ x ∂μ, x ∈ s := ae_iff.mpr ms
  have na : ∀ᵐ x ∂ν, x ∈ s := ae_iff.mpr ns
  have integ (m : Measure ℝ) [IsProbabilityMeasure m] (ha : ∀ᵐ x ∂m, x ∈ s) (j : ℕ) :
      Integrable (fun x : ℝ => x^j) m := by
    have h := ContinuousOn.integrableOn_compact (μ := m) mc (continuous_id.pow j).continuousOn
    change Integrable (fun x : ℝ => x^j) (m.restrict s) at h
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at h
  have pos (m : Measure ℝ) [IsProbabilityMeasure m] (ha : ∀ᵐ x ∂m, x ∈ s) :
      m.real (Set.Ioi 0) = 1 - m.real {0} := by
    have hc : (Set.Ioi (0:ℝ)) =ᵐ[m] ({0}:Set ℝ)ᶜ := by
      filter_upwards [ha] with x hx
      change (0 < x) = (x ∉ ({0} : Set ℝ))
      apply propext
      rcases hx with hx | hx
      · simp [Set.mem_singleton_iff.mp hx]
      · have hpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
        simp [hpos,hpos.ne']
    have ht := measureReal_add_measureReal_compl (μ := m) (measurableSet_singleton (0:ℝ))
    rw [measureReal_congr hc]
    have hu : m.real Set.univ = 1 := by simp [measureReal_def]
    rw [hu] at ht
    exact eq_sub_of_add_eq' ht
  refine ⟨⟨μ,mp⟩,⟨ν,np⟩,⟨fun j hj => ⟨integ μ ma j,integ ν na j,he j hj⟩,ma,na,hm,hn⟩,?_⟩
  change 1/4 ≤ ν.real (Set.Ioi 0) - μ.real (Set.Ioi 0)
  rw [pos μ ma,pos ν na]
  linarith

end AgnGaussTomo.Supplement
end

open MeasureTheory QuantumFunctionalEstimation.Master.Supplement

theorem solution :
    ∀ K : ℕ, 2 ≤ K → ∃ μ₀ μ₁ : ProbabilityMeasure ℝ,
      MatchingOn K ({0} ∪ Set.Icc 1 (100 * (K : ℝ)^2)) 1 μ₀ μ₁ ∧
        1 / 4 ≤ positiveMass μ₁ - positiveMass μ₀ := by
  intro K hK
  exact AgnGaussTomo.Supplement.rank_moment_interface K (by omega)
