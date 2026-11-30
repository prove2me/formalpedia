-- Prove2me | solution 1 for S0304.sharp_integer_tail_with_bounded_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:39:51.728219+00:00
-- url     : https://prove2.me/submissions/93fbdd45-9476-4f8e-864f-a62cfa74abe1

import Definitions.hex_30.hex_db.Def_B66S0304
import Mathlib.Tactic.LinearCombination

namespace S0304

/-- The adjacent-integer quadratic majorizes the tail indicator pointwise. -/
theorem low_quadratic_majorant (j t n : ℕ) (hjt : j + 1 < t) :
    (if t ≤ n then (1 : ℝ) else 0) ≤
      (((n : ℝ) - j) * ((n : ℝ) - j - 1)) /
        (((t : ℝ) - j) * ((t : ℝ) - j - 1)) := by
  have hreal : (j : ℝ) + 1 < (t : ℝ) := by exact_mod_cast hjt
  have hj : (0 : ℝ) < (t : ℝ) - j := by linarith
  have hj1 : (0 : ℝ) < (t : ℝ) - j - 1 := by linarith
  have hden : (0 : ℝ) < ((t : ℝ) - j) * ((t : ℝ) - j - 1) :=
    mul_pos hj hj1
  by_cases htail : t ≤ n
  · have htn : (t : ℝ) ≤ n := by exact_mod_cast htail
    have hdiff : 0 ≤ ((n : ℝ) - j) - ((t : ℝ) - j) := by linarith
    have hsum : 0 ≤ ((n : ℝ) - j) + ((t : ℝ) - j) - 1 := by linarith
    have hprod : (((t : ℝ) - j) * ((t : ℝ) - j - 1)) ≤
        (((n : ℝ) - j) * ((n : ℝ) - j - 1)) := by
      nlinarith [mul_nonneg hdiff hsum]
    have hle := (div_le_div_iff_of_pos_right hden).2 hprod
    have hself : ((t : ℝ) - j) * ((t : ℝ) - j - 1) /
        (((t : ℝ) - j) * ((t : ℝ) - j - 1)) = 1 := div_self hden.ne'
    rw [hself] at hle
    simpa [htail] using hle
  · have hnt : n < t := Nat.lt_of_not_ge htail
    by_cases hnj : n ≤ j
    · have hn0 : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hnj
      have hn1 : (n : ℝ) - j - 1 ≤ 0 := by linarith
      have hnonneg : 0 ≤ ((n : ℝ) - j) * ((n : ℝ) - j - 1) := by
        apply mul_nonneg_of_nonpos_of_nonpos
        · linarith
        · exact hn1
      simpa [htail] using (div_nonneg hnonneg hden.le)
    · have hjn : j + 1 ≤ n := by omega
      have hn0 : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - j - 1 := by linarith
      have hnonneg : 0 ≤ ((n : ℝ) - j) * ((n : ℝ) - j - 1) :=
        mul_nonneg (by linarith) hn1
      simpa [htail] using (div_nonneg hnonneg hden.le)

theorem low_extremizer_moments (μ v : ℝ) (j t : ℕ) (hjt : j + 1 < t) :
    lowWeightAtJ μ (lowWeightAtT μ v j t) j t +
      lowWeightAtSucc μ (lowWeightAtT μ v j t) j t +
      lowWeightAtT μ v j t = 1 ∧
    (j : ℝ) * lowWeightAtJ μ (lowWeightAtT μ v j t) j t +
      ((j + 1 : ℕ) : ℝ) * lowWeightAtSucc μ (lowWeightAtT μ v j t) j t +
      (t : ℝ) * lowWeightAtT μ v j t = μ ∧
    (j : ℝ)^2 * lowWeightAtJ μ (lowWeightAtT μ v j t) j t +
      ((j + 1 : ℕ) : ℝ)^2 * lowWeightAtSucc μ (lowWeightAtT μ v j t) j t +
      (t : ℝ)^2 * lowWeightAtT μ v j t = v := by
  have hreal : (j : ℝ) + 1 < (t : ℝ) := by exact_mod_cast hjt
  have hjt0 : (t : ℝ) - (j : ℝ) ≠ 0 := by
    have hpos : 0 < (t : ℝ) - (j : ℝ) := by linarith
    exact ne_of_gt hpos
  have hjtFactor : (t : ℝ) - (j : ℝ) - 1 ≠ 0 := by
    have hpos : 0 < (t : ℝ) - (j : ℝ) - 1 := by linarith
    exact ne_of_gt hpos
  have hjt2 : -1 - (j : ℝ) + (t : ℝ) ≠ 0 := by
    have hpos : 0 < -1 - (j : ℝ) + (t : ℝ) := by linarith
    exact ne_of_gt hpos
  have hden : ((t : ℝ) - (j : ℝ)) * ((t : ℝ) - (j : ℝ) - 1) ≠ 0 :=
    mul_ne_zero hjt0 hjtFactor
  unfold lowWeightAtJ lowWeightAtSucc lowWeightAtT
  simp only [Nat.cast_add, Nat.cast_one]
  constructor
  · field_simp [hjt0, hjtFactor, hden]
    <;> ring
  constructor
  · field_simp [hjt0, hjtFactor, hden]
    <;> ring
  · field_simp [hjt0, hjtFactor, hden]
    <;> ring

private theorem quad {p : ℕ → ℝ} {μ s : ℝ} (P : HasSum p 1) (U : HasSum (fun n : ℕ => (n:ℝ)*p n) μ)
    (V : HasSum (fun n : ℕ => (n:ℝ)^2*p n) s) (j : ℕ) :
    HasSum (fun n : ℕ => ((n:ℝ)-j)*((n:ℝ)-j-1)*p n) (s-(2*(j:ℝ)+1)*μ+j*((j:ℝ)+1)) := by
  have eq (n : ℕ) : ((n:ℝ)-j)*((n:ℝ)-j-1)*p n =
      (n:ℝ)^2*p n-(2*(j:ℝ)+1)*((n:ℝ)*p n)+((j:ℝ)*(j+1))*p n := by ring
  simp_rw [eq]; simpa only [mul_one] using (V.sub (U.mul_left (2*(j:ℝ)+1))).add (P.mul_left ((j:ℝ)*(j+1)))
private theorem posQuad (j n : ℕ) : 0 ≤ ((n:ℝ)-j)*((n:ℝ)-j-1) := by
  rcases le_total n j with h|h
  · have x : (n:ℝ)≤j := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · by_cases z : n=j
    · simp [z]
    · have x : (j:ℝ)+1≤n := by exact_mod_cast (show j+1≤n by omega)
      exact mul_nonneg (by linarith) (by linarith)
private theorem momentIneq {t : ℕ} {μ v a : ℝ} (fe : feasible μ v t a) (j : ℕ) :
    0≤v-(2*(j:ℝ)+1)*μ+j*((j:ℝ)+1) := by
  obtain ⟨p,s,n,P,U,V,sv,_⟩ := fe
  have h := (quad P U V j).nonneg (fun x => mul_nonneg (posQuad j x) (n x)); linarith
private theorem upperLow {μ v a : ℝ} {j t : ℕ} (fe : feasible μ v t a) (lt : j+1<t) :
    a≤lowWeightAtT μ v j t := by
  obtain ⟨p,s,n,P,U,V,sv,T⟩ := fe
  have hl : (j:ℝ)+1<t := by exact_mod_cast lt
  let D := ((t:ℝ)-j)*((t:ℝ)-j-1)
  have hd : 0<D := mul_pos (by linarith) (by linarith)
  apply (le_div_iff₀ hd).mpr
  have bound (x : ℕ) : D*((if t≤x then (1:ℝ) else 0)*p x) ≤ ((x:ℝ)-j)*((x:ℝ)-j-1)*p x := by
    rw [←mul_assoc,mul_comm D]; exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).1 (low_quadratic_majorant j t x lt)) (n x)
  have h := hasSum_le bound (T.mul_left D) (quad P U V j)
  change D*a≤_ at h; linarith [mul_comm a D]
private theorem upperHigh {μ v a : ℝ} {t : ℕ} (fe : feasible μ v t a) (ht : 0<t) : a≤μ/t := by
  obtain ⟨p,s,nn,P,U,V,sv,T⟩ := fe
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  apply (le_div_iff₀ ht').mpr
  have h (x : ℕ) : (t:ℝ)*((if t≤x then (1:ℝ) else 0)*p x) ≤ x*p x := by
    by_cases hx : t≤x
    · simpa [hx] using mul_le_mul_of_nonneg_right (show (t:ℝ)≤x by exact_mod_cast hx) (nn x)
    · simp [hx,mul_nonneg (Nat.cast_nonneg x) (nn x)]
  simpa [mul_comm a] using hasSum_le h (T.mul_left (t:ℝ)) U
private theorem build {μ v : ℝ} {j t : ℕ} (lt : j+1<t) (x y z : ℝ) (xp : 0≤x) (yp : 0≤y) (zp : 0≤z)
    (tot : x+y+z=1) (mean : (j:ℝ)*x+((j+1:ℕ):ℝ)*y+t*z=μ)
    (second : (j:ℝ)^2*x+((j+1:ℕ):ℝ)^2*y+(t:ℝ)^2*z≤v) : feasible μ v t z := by
  let d (a n : ℕ) (w : ℝ) := if n=a then w else 0
  let p := fun n => d j n x+d (j+1) n y+d t n z
  have one (g : ℕ → ℝ) (i : ℕ) (w : ℝ) : HasSum (fun n => g n*d i n w) (g i*w) := by
    convert hasSum_ite_eq i (g i*w) using 1; funext n; by_cases h : n=i <;> simp [d,h]
  have eval (g : ℕ → ℝ) : HasSum (fun n => g n*p n) (g j*x+g (j+1)*y+g t*z) := by
    simpa [p,mul_add] using ((one g j x).add (one g (j+1) y)).add (one g t z)
  refine ⟨p,_,fun n => ?_,?_,?_,eval (fun n => (n:ℝ)^2),second,?_⟩
  · dsimp [p,d]; split_ifs <;> linarith
  · simpa [tot] using eval (fun _ => 1)
  · rw [←mean]; exact eval (fun n => (n:ℝ))
  · simpa [show ¬t≤j by omega,show ¬t≤j+1 by omega] using eval (fun n => if t≤n then 1 else 0)
end S0304
open S0304

theorem solution (t : ℕ) (μ v : ℝ) (ht : 2≤t) (hm : 0<μ) (mt : μ<t)
    (possible : ∃ a, S0304.feasible μ v t a) :
    IsGreatest {a : ℝ | S0304.feasible μ v t a} (S0304.envelope μ v t) := by
  obtain ⟨a,fe⟩ := possible
  by_cases low : v≤(t:ℝ)*μ
  · rw [envelope,if_pos low]
    let j := index μ v t
    let κ := ((t:ℝ)*μ-v)/(t-μ)
    have ht' : (2:ℝ)≤t := by exact_mod_cast ht
    have dt : 0<(t:ℝ)-μ := sub_pos.mpr mt
    have kp : 0≤κ := div_nonneg (sub_nonneg.mpr low) dt.le
    have kEq : κ*((t:ℝ)-μ)=(t:ℝ)*μ-v := div_mul_cancel₀ _ dt.ne'
    have upper := momentIneq fe (t-1)
    rw [Nat.cast_sub (by omega : 1≤t),Nat.cast_one] at upper
    have kcap : κ≤(t:ℝ)-1 := (div_le_iff₀ dt).mpr (by nlinarith)
    have jlt : j+1<t := by have h : j≤t-2 := min_le_left _ _; omega
    have jR : (j:ℝ)+1<t := by exact_mod_cast jlt
    have jk : (j:ℝ)≤κ := (show (j:ℝ)≤(⌊κ⌋₊:ℝ) by exact_mod_cast (min_le_right (t-2) ⌊κ⌋₊)).trans (Nat.floor_le kp)
    have kj : κ≤(j:ℝ)+1 := by
      by_cases h : t-2≤⌊κ⌋₊
      · have eq : j=t-2 := min_eq_left h; rw [eq,Nat.cast_sub ht]; norm_num; linarith
      · have eq : j=⌊κ⌋₊ := min_eq_right (show ⌊κ⌋₊≤t-2 by omega); rw [eq]; exact (Nat.lt_floor_add_one _).le
    let z := lowWeightAtT μ v j t
    let y := lowWeightAtSucc μ z j t
    let x := lowWeightAtJ μ z j t
    have den : 0<((t:ℝ)-j)*(t-j-1) := mul_pos (by linarith) (by linarith)
    have zp : 0≤z := div_nonneg (momentIneq fe j) den.le
    obtain ⟨total,mean,sec⟩ := low_extremizer_moments μ v j t jlt
    change x+y+z=1 at total
    change (j:ℝ)*x+((j+1:ℕ):ℝ)*y+t*z=μ at mean
    change (j:ℝ)^2*x+((j+1:ℕ):ℝ)^2*y+(t:ℝ)^2*z=v at sec
    have mean' := mean; have sec' := sec; push_cast at mean' sec'
    have ye : y*((t:ℝ)-j-1)=(t:ℝ)*μ-v-j*(t-μ) := by
      linear_combination -sec' + (t+j)*mean' - (t:ℝ)*j*total
    have xe : x*((t:ℝ)-j) = ((j:ℝ)+1)*(t-μ)-((t:ℝ)*μ-v) := by
      linear_combination sec' - ((t:ℝ)+j+1)*mean' + (t:ℝ)*(j+1)*total
    have yp : 0≤y := by apply nonneg_of_mul_nonneg_left _ (show (0:ℝ)<t-j-1 by linarith); rw [ye]; nlinarith [mul_le_mul_of_nonneg_right jk dt.le]
    have xp : 0≤x := by apply nonneg_of_mul_nonneg_left _ (show (0:ℝ)<t-j by linarith); rw [xe]; nlinarith [mul_le_mul_of_nonneg_right kj dt.le]
    exact ⟨build jlt x y z xp yp zp total mean sec.le,fun _ h => upperLow h jlt⟩
  · rw [envelope,if_neg low]
    have pos : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
    have p := div_nonneg hm.le pos.le
    have bound : μ/(t:ℝ)≤1 := (div_le_one pos).mpr mt.le
    refine ⟨build (j:=0) (by omega) (1-μ/t) 0 (μ/t) (by linarith) le_rfl p (by ring) ?_ ?_,fun _ h => upperHigh h (by omega)⟩
    · simpa [mul_div_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne',mul_comm]
    · have eq : (t:ℝ)^2*(μ/t)=t*μ := by field_simp
      simp [eq,le_of_not_ge low]
