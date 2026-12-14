-- Prove2me | solution 1 for InfoCausalityTLM.eq_A26_A27
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T22:45:21.66414+00:00
-- url     : https://prove2.me/submissions/f1904393-0b53-4354-89e1-4d398a37d193
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol
import Theorems.hex_d3.hex_d3.Thm_InfoCausalityTLM_eq_A23
import Theorems.hex_ac.hex_4d.Thm_InfoCausalityTLM_eq_A24_A25

namespace InfoCausalityTLM

open Filter
open scoped Topology

theorem probabilityA (P : Behaviour) (hP : IsNSBox P) (a x y : Fin 2) :
    (∑ b, P a b x y) = margA P a x := by
  fin_cases y
  · rfl
  · exact (hP.noSignalingA a x).symm

theorem probabilityB (P : Behaviour) (hP : IsNSBox P) (b x y : Fin 2) :
    (∑ a, P a b x y) = margB P b y := by
  fin_cases x
  · rfl
  · exact (hP.noSignalingB b y).symm

theorem margA_sum (P : Behaviour) (hP : IsNSBox P) (x : Fin 2) :
    ∑ a, margA P a x = 1 := hP.normalized x 0

theorem margB_sum (P : Behaviour) (hP : IsNSBox P) (y : Fin 2) :
    ∑ b, margB P b y = 1 := by
  unfold margB
  rw [Finset.sum_comm]
  exact hP.normalized 0 y

theorem margA_nonneg (P : Behaviour) (hP : IsNSBox P) (a x : Fin 2) :
    0 ≤ margA P a x := Finset.sum_nonneg fun b _ => hP.nonneg a b x 0

theorem margB_pos (P : Behaviour) (hP : IsNSBox P) (hB : ∀ y, |corrB P y| < 1)
    (b y : Fin 2) : 0 < margB P b y := by
  have hsum := margB_sum P hP y
  have hb := abs_lt.mp (hB y)
  simp only [corrB, Fin.sum_univ_two] at hb
  norm_num [sgn] at hb
  rw [Fin.sum_univ_two] at hsum
  fin_cases b
  · change 0 < margB P 0 y
    linarith [hb.1]
  · change 0 < margB P 1 y
    linarith [hb.2]

theorem variance_pos {s : ℝ} (hs : |s| < 1) : 0 < 1 - s ^ 2 := by
  rw [← sq_abs]
  have := abs_nonneg s
  nlinarith

theorem corrA_entries (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) :
    corrA P x = (P 0 0 x y + P 0 1 x y) - (P 1 0 x y + P 1 1 x y) := by
  simp only [corrA, ← probabilityA P hP _ x y, Fin.sum_univ_two]
  norm_num [sgn] <;> ring

theorem corrB_entries (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) :
    corrB P y = (P 0 0 x y + P 1 0 x y) - (P 0 1 x y + P 1 1 x y) := by
  simp only [corrB, ← probabilityB P hP _ x y, Fin.sum_univ_two]
  norm_num [sgn] <;> ring

theorem corrAB_entries (P : Behaviour) (x y : Fin 2) :
    corrAB P x y = P 0 0 x y - P 0 1 x y - P 1 0 x y + P 1 1 x y := by
  have h : (1 : Fin 2) + 1 = 0 := by decide
  norm_num [corrAB, Fin.sum_univ_two, h, sgn]
  <;> ring

theorem abs_D_le_one (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (x y : Fin 2) : |D P x y| ≤ 1 := by
  have ha := variance_pos (hnd.1 x)
  have hb := variance_pos (hnd.2 y)
  have hr := mul_pos ha hb
  have hcov :
      (corrAB P x y - corrA P x * corrB P y) ^ 2 ≤
        (1 - corrA P x ^ 2) * (1 - corrB P y ^ 2) := by
    rw [corrA_entries P hP x y, corrB_entries P hP x y, corrAB_entries]
    let a := P 0 0 x y
    let b := P 0 1 x y
    let c := P 1 0 x y
    let d := P 1 1 x y
    change (a - b - c + d - (a + b - (c + d)) * (a + c - (b + d))) ^ 2 ≤
      (1 - (a + b - (c + d)) ^ 2) * (1 - (a + c - (b + d)) ^ 2)
    have hs : a + b + (c + d) = 1 := by simpa [Fin.sum_univ_two, a, b, c, d] using hP.normalized x y
    have hsum : a + b + c + d = 1 := by linarith
    have hvarianceA : 1 - (a + b - (c + d)) ^ 2 = 4 * ((a + b) * (c + d)) := by
      linear_combination -(a + b + c + d + 1) * hsum
    have hvarianceB : 1 - (a + c - (b + d)) ^ 2 = 4 * ((a + c) * (b + d)) := by
      linear_combination -(a + b + c + d + 1) * hsum
    have hcovariance :
        a - b - c + d - (a + b - (c + d)) * (a + c - (b + d)) = 4 * (a*d - b*c) := by
      linear_combination -(a - b - c + d) * hsum
    rw [hvarianceA, hvarianceB, hcovariance]
    have hcalc :
        (4 * ((a + b) * (c + d))) * (4 * ((a + c) * (b + d))) - (4 * (a*d - b*c)) ^ 2 =
          16 * (a*b*c + a*b*d + a*c*d + b*c*d) * (a+b+c+d) := by ring
    rw [hsum, mul_one] at hcalc
    have ha' : 0 ≤ a := hP.nonneg 0 0 x y
    have hb' : 0 ≤ b := hP.nonneg 0 1 x y
    have hc' : 0 ≤ c := hP.nonneg 1 0 x y
    have hd' : 0 ≤ d := hP.nonneg 1 1 x y
    have hn : 0 ≤ 16 * (a*b*c + a*b*d + a*c*d + b*c*d) := by positivity
    linarith
  rw [D, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.2 hr),
    one_mul]
  have hs := Real.sq_sqrt hr.le
  rw [← sq_abs] at hcov
  nlinarith [abs_nonneg (corrAB P x y - corrA P x * corrB P y), Real.sqrt_nonneg
    ((1 - corrA P x ^ 2) * (1 - corrB P y ^ 2))]

end InfoCausalityTLM

namespace InfoCausalityTLM

open Filter
open scoped Topology

/-- The determinant bound in (A25), optimized over (A26). -/
theorem weighted_landau (a b c d t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : 0 < t)
    (hr : t = Real.sqrt (b*c / (a*d))) :
    (t*a+b)*(c/t+d) = (Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d)^2 := by
  have had : 0 < a*d := by
    rcases (mul_nonneg ha hd).eq_or_lt with hadd | hadd
    · simp [← hadd] at hr
      linarith
    · exact hadd
  have hbc : 0 < b*c := by
    rcases (mul_nonneg hb hc).eq_or_lt with hbcc | hbcc
    · simp [← hbcc] at hr
      linarith
    · exact hbcc
  have hts : t^2 = (b*c)/(a*d) := hr ▸ Real.sq_sqrt (div_nonneg hbc.le had.le)
  have hroot : t*(a*d) = (Real.sqrt a * Real.sqrt c) * (Real.sqrt b * Real.sqrt d) := by
    have hl : 0 ≤ t * (a*d) := by positivity
    have hh : 0 ≤ (Real.sqrt a * Real.sqrt c) * (Real.sqrt b * Real.sqrt d) := by positivity
    have hts' : t^2*(a*d) = b*c := (eq_div_iff had.ne').mp hts
    have heq : (t*(a*d))^2 = ((Real.sqrt a * Real.sqrt c) *
        (Real.sqrt b * Real.sqrt d))^2 := by
      rw [mul_pow t, mul_pow (Real.sqrt a * Real.sqrt c), mul_pow (Real.sqrt a),
        mul_pow (Real.sqrt b),
        Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd, pow_two (a*d)]
      calc
        t ^ 2 * (a * d * (a * d)) = t ^ 2 * (a * d) * (a * d) := by ring
        _ = _ := by rw [hts']; ring
    nlinarith
  have hinv : (b*c)/t = t*(a*d) := by
    apply (div_eq_iff ht.ne').2
    have := (eq_div_iff had.ne').mp hts
    nlinarith
  calc
    (t*a+b)*(c/t+d) = a*c+b*d + t*(a*d) + (b*c)/t := by
      field_simp
      <;> ring
    _ = _ := by
      rw [hinv, hroot, add_sq, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hc,
        Real.sq_sqrt hb, Real.sq_sqrt hd]
      ring

theorem landau_of_all_weights
    (a b c d z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hw : ∀ t : ℝ, 0 < t → z^2 ≤ (t*a+b)*(c/t+d)) :
    |z| ≤ Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d := by
  have hstep (s : ℝ) (hs : 0 < s) :
      z^2 ≤ (Real.sqrt (a+s)*Real.sqrt (c+s) + Real.sqrt (b+s)*Real.sqrt (d+s))^2 := by
    let t := Real.sqrt ((b+s)*(c+s)/((a+s)*(d+s)))
    have ht : 0 < t := by dsimp [t]; positivity
    rw [← weighted_landau (a+s) (b+s) (c+s) (d+s) t (by positivity) (by positivity)
      (by positivity) (by positivity) ht rfl]
    refine (hw t ht).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · have h := mul_nonneg ht.le hs.le
      nlinarith
    · exact add_le_add (div_le_div_of_nonneg_right (by linarith) ht.le) (by linarith)
  have hl : ContinuousAt (fun s : ℝ =>
      (Real.sqrt (a+s)*Real.sqrt (c+s) + Real.sqrt (b+s)*Real.sqrt (d+s))^2) 0 := by
    fun_prop
  have hevent : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hsq := ge_of_tendsto
    (hl.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0)))
    (hevent.mono hstep)
  simp only [add_zero] at hsq
  rw [← sq_abs] at hsq
  have hpos : 0 ≤ Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d := by positivity
  nlinarith [abs_nonneg z]

end InfoCausalityTLM

namespace InfoCausalityTLM

theorem _root_.solution (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P) :
    (∀ ε : ℝ, -1 < ε → ε < 1 →
      (1 + ε) / (1 - ε) =
          Real.sqrt ((1 - D P 0 1 ^ 2) * (1 - D P 1 0 ^ 2) /
            ((1 - D P 0 0 ^ 2) * (1 - D P 1 1 ^ 2))) →
      (D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1) ^ 2 ≤
          ((1 + ε) / (1 - ε) * (1 - D P 0 0 ^ 2) + 1 - D P 0 1 ^ 2) *
            ((1 - ε) / (1 + ε) * (1 - D P 1 0 ^ 2) + 1 - D P 1 1 ^ 2) →
      |D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1| ≤
        Real.sqrt (1 - D P 0 0 ^ 2) * Real.sqrt (1 - D P 1 0 ^ 2)
          + Real.sqrt (1 - D P 0 1 ^ 2) * Real.sqrt (1 - D P 1 1 ^ 2)) ∧
    (ParityGIC P →
      |D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1| ≤
        Real.sqrt (1 - D P 0 0 ^ 2) * Real.sqrt (1 - D P 1 0 ^ 2)
          + Real.sqrt (1 - D P 0 1 ^ 2) * Real.sqrt (1 - D P 1 1 ^ 2)) := by
  let a := 1 - D P 0 0 ^ 2
  let b := 1 - D P 0 1 ^ 2
  let c := 1 - D P 1 0 ^ 2
  let d := 1 - D P 1 1 ^ 2
  let z := D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1
  have hnon (x y : Fin 2) : 0 ≤ 1 - D P x y ^ 2 := by
    have hh := abs_D_le_one P hP hnd x y
    rw [← sq_abs]
    nlinarith [abs_nonneg (D P x y)]
  have ha : 0 ≤ a := hnon 0 0
  have hb : 0 ≤ b := hnon 0 1
  have hc : 0 ≤ c := hnon 1 0
  have hd : 0 ≤ d := hnon 1 1
  have hprod : 0 ≤ Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d := by positivity
  constructor
  · intro ε hε0 hε1 hr hdet
    let t := (1+ε)/(1-ε)
    have hp : 0 < 1 + ε := by linarith
    have hm : 0 < 1 - ε := by linarith
    have ht : 0 < t := div_pos hp hm
    have hct : c/t = ((1-ε)/(1+ε))*c := by
      rw [div_eq_mul_inv]
      simp [t, inv_div, mul_comm]
    have hineq : z^2 ≤ (t*a+b)*(c/t+d) := by
      rw [hct]
      simpa only [t,a,b,c,d,z, ← add_sub_assoc] using hdet
    rw [weighted_landau a b c d t ha hb hc hd ht hr, ← sq_abs] at hineq
    change |z| ≤ Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d
    nlinarith [abs_nonneg z]
  · intro hGIC
    apply landau_of_all_weights a b c d z ha hb hc hd
    intro t ht
    let ε := (t-1)/(t+1)
    have ht' : 0 < t+1 := by linarith
    have he₀ : -1 < ε := (lt_div_iff₀ ht').2 (by linarith)
    have he₁ : ε < 1 := (div_lt_iff₀ ht').2 (by linarith)
    have heq₁ : (1+ε)/(1-ε) = t := by
      apply (div_eq_iff (by linarith : 1-ε ≠ 0)).2
      dsimp [ε]
      field_simp
      <;> ring
    have heq₂ : (1-ε)/(1+ε) = t⁻¹ := by
      simpa [inv_div] using congrArg (fun x : ℝ => x⁻¹) heq₁
    have ⟨h1, _, h2⟩ := eq_A24_A25 P hP hnd ε he₀ he₁
    have hh := h2.mp (h1.mp (eq_A23 P hP hnd hGIC ε he₀.le he₁.le))
    rw [heq₁, heq₂] at hh
    change z^2 ≤ (t*a+b)*(c/t+d)
    rw [div_eq_mul_inv, mul_comm c t⁻¹]
    simpa only [a,b,c,d,z, ← add_sub_assoc] using hh

end InfoCausalityTLM

