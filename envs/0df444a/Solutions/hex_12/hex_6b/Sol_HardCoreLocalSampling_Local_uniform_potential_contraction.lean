-- Prove2me | solution 1 for HardCoreLocalSampling.Local.uniform_potential_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:15:40.12114+00:00
-- url     : https://prove2.me/submissions/dfea95cc-963c-433d-8565-d13e8030b4a5

import Mathlib
import Definitions.hex_fa.hex_97.Def_HardCoreLocalSampling_Local_Params

namespace L7Aux
open HardCoreLocalSampling.Local

lemma MA_cf_pos (m : ℕ) (hm : 3 ≤ m) : 0 < criticalFugacity m := by
  unfold criticalFugacity
  have h1 : (0:ℚ) < ((m-1:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < m-1)
  have h2 : (0:ℚ) < ((m-2:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < m-2)
  positivity

lemma MA_cf_succ_le (n : ℕ) : criticalFugacity (n+4) ≤ criticalFugacity (n+3) := by
  unfold criticalFugacity
  have e1 : n+4-1 = n+3 := by omega
  have e2 : n+4-2 = n+2 := by omega
  have e3 : n+3-1 = n+2 := by omega
  have e4 : n+3-2 = n+1 := by omega
  rw [e1, e2, e3, e4]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : ((n:ℚ)+3)*((n:ℚ)+1) ≤ ((n:ℚ)+2)^2 := by nlinarith
  calc ((n:ℚ)+3)^(n+3) * ((n:ℚ)+1)^(n+3) = (((n:ℚ)+3)*((n:ℚ)+1))^(n+3) := by rw [mul_pow]
     _ ≤ (((n:ℚ)+2)^2)^(n+3) := pow_le_pow_left₀ (by positivity) h _
     _ = ((n:ℚ)+2)^(n+2) * ((n:ℚ)+2)^(n+4) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega

lemma MA_cf_anti (m m' : ℕ) (hm : 3 ≤ m) (h : m ≤ m') :
    criticalFugacity m' ≤ criticalFugacity m := by
  induction m', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
    exact (MA_cf_succ_le n).trans ih

lemma MA_bern (d : ℕ) (hd : 2 ≤ d) (x : ℝ) (hx : 0 ≤ x) :
    (d:ℝ)^d/((d:ℝ)-1)^(d+1) * (((d:ℝ)^2-1)*x - 1) ≤ (1+x)^(d+1) := by
  have hD : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : (0:ℝ) < (d:ℝ) - 1 := by linarith
  have hD0 : (0:ℝ) < (d:ℝ) := by linarith
  set q : ℝ := (d:ℝ)/((d:ℝ)-1) with hqdef
  set u : ℝ := (1+x)*((d:ℝ)-1)/(d:ℝ) with hudef
  have hu0 : 0 ≤ u := by positivity
  have hb := one_add_mul_le_pow (a := u-1) (by linarith) (d+1)
  rw [add_sub_cancel] at hb
  have hq : 0 < q^(d+1) := by positivity
  have e1 : (d:ℝ)^d/((d:ℝ)-1)^(d+1) * (((d:ℝ)^2-1)*x - 1)
      = q^(d+1) * (1 + ((d+1:ℕ):ℝ)*(u-1)) := by
    rw [hqdef, hudef, div_pow]; push_cast; field_simp; ring
  have e2 : (1+x)^(d+1) = q^(d+1) * u^(d+1) := by
    rw [← mul_pow]; congr 1; rw [hqdef, hudef]; field_simp
  rw [e1, e2]; exact mul_le_mul_of_nonneg_left hb hq.le

lemma MA_main_real (d : ℕ) (hd : 2 ≤ d) (lam L lc t : ℝ) (hl : 0 < lam) (hlc : lam < lc)
    (hLc : lc ≤ L) (hL : L = (d:ℝ)^d/((d:ℝ)-1)^(d+1)) (ht : 1 ≤ t) :
    lam/(t^d+lam) * ((d:ℝ)^2*(t-1)/t) ≤ lam*(1+lc)/(lc*(1+lam)) := by
  have hlc0 : 0 < lc := by linarith
  have hL0 : 0 < L := by linarith
  have hb := MA_bern d hd (t-1) (by linarith)
  rw [← hL, add_sub_cancel] at hb
  have htd : 1 ≤ t^d := one_le_pow₀ ht
  have hA : t ≤ t^(d+1) := by rw [pow_succ]; nlinarith
  have h2 : (d:ℝ)^2 * L * (t-1) ≤ t^(d+1) + L * t := by nlinarith
  have step1 : lam/(t^d+lam) * ((d:ℝ)^2*(t-1)/t) ≤ lam*(1+L)/(L*(1+lam)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 1 + lam)
    have k2 := mul_nonneg (by linarith : (0:ℝ) ≤ L - lam) (by linarith : (0:ℝ) ≤ t^(d+1) - t)
    have k3 : t^(d+1) = t^d * t := pow_succ _ _
    have k4 := mul_le_mul_of_nonneg_left
      (show (d:ℝ)^2 * L * (t-1) * (1+lam) ≤ (1+L) * (t^(d+1) + lam*t) by nlinarith) hl.le
    rw [k3] at k4
    linear_combination k4
  refine step1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hl (by linarith : (0:ℝ) < 1 + lam)]

lemma MA_cf_real (d : ℕ) (hd : 1 ≤ d) :
    ((criticalFugacity (d+1) : ℚ) : ℝ) = (d:ℝ)^d/((d:ℝ)-1)^(d+1) := by
  unfold criticalFugacity
  have e1 : d+1-1 = d := by omega
  have e2 : d+1-2 = d-1 := by omega
  rw [e1, e2]; push_cast [Nat.cast_sub hd]; ring

theorem L7_contraction_R (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (d : ℕ) (hd : d ≤ Δ - 1)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ((lam : ℝ) * ∏ i, (1 + x i)⁻¹) / (1 + (lam : ℝ) * ∏ i, (1 + x i)⁻¹) *
      (∑ i, Real.sqrt (x i / (1 + x i))) ^ 2 ≤
      (lam:ℝ) * (1 + (criticalFugacity Δ : ℝ)) / ((criticalFugacity Δ : ℝ) * (1 + (lam:ℝ))) := by
  obtain ⟨h3, hl0, hlc⟩ := hs
  have hρR : (0:ℝ) < (lam:ℝ) * (1 + (criticalFugacity Δ : ℝ)) /
      ((criticalFugacity Δ : ℝ) * (1 + (lam:ℝ))) := by
    have : (0:ℝ) < (criticalFugacity Δ : ℝ) := by exact_mod_cast MA_cf_pos Δ h3
    have : (0:ℝ) < (lam:ℝ) := by exact_mod_cast hl0
    positivity
  have hlamR : (0:ℝ) < (lam:ℝ) := by exact_mod_cast hl0
  have hcpos := MA_cf_pos Δ h3
  have hlcR : (lam:ℝ) < (criticalFugacity Δ : ℝ) := by exact_mod_cast hlc
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · subst hd0; simp; exact hρR.le

  set P : ℝ := ∏ i, (1 + x i) with hPdef
  have hP1 : 1 ≤ P := by
    calc (1:ℝ) = ∏ _i : Fin d, (1:ℝ) := by simp
      _ ≤ P := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => by linarith [hx i])
  have hP0 : 0 < P := by linarith
  have hG : (lam:ℝ) * ∏ i, (1 + x i)⁻¹ = (lam:ℝ) / P := by
    rw [Finset.prod_inv_distrib, div_eq_mul_inv]
  set a : Fin d → ℝ := fun i => (1 + x i)⁻¹ with hadef
  have ha0 : ∀ i, 0 ≤ a i := fun i => by have := hx i; simp only [hadef]; positivity
  have hdR : (0:ℝ) < d := by exact_mod_cast hd1

  have hCS : (∑ i, Real.sqrt (x i / (1 + x i))) ^ 2 ≤ (d:ℝ) * ((d:ℝ) - ∑ i, a i) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => Real.sqrt (x i / (1 + x i)))
    simp only [Finset.card_univ, Fintype.card_fin] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    have : ∀ i, Real.sqrt (x i / (1 + x i)) ^ 2 = 1 - a i := by
      intro i; have := hx i
      rw [Real.sq_sqrt (by positivity)]; simp only [hadef]; field_simp; ring
    simp only [this, Finset.sum_sub_distrib]; simp

  set t : ℝ := P ^ ((1:ℝ)/d) with htdef
  have ht1 : 1 ≤ t := Real.one_le_rpow hP1 (by positivity)
  have ht0 : 0 < t := by linarith
  have htd : t ^ d = P := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; field_simp; simp
  have hAMGM : (d:ℝ) * t⁻¹ ≤ ∑ i, a i := by
    have h := Real.geom_mean_le_arith_mean_weighted (s := (Finset.univ : Finset (Fin d)))
      (fun _ => (1:ℝ)/d) a (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => ha0 i)
    rw [Real.finsetProd_rpow _ _ (fun i _ => ha0 i), ← Finset.mul_sum] at h
    have hprod : ∏ i, a i = P⁻¹ := by simp only [hadef]; rw [Finset.prod_inv_distrib]
    rw [hprod, Real.inv_rpow hP0.le, ← htdef] at h
    have := mul_le_mul_of_nonneg_left h hdR.le
    rwa [← mul_assoc, mul_one_div_cancel hdR.ne', one_mul] at this
  have hS : (∑ i, Real.sqrt (x i / (1 + x i))) ^ 2 ≤ (d:ℝ)^2 * (t-1) / t := by
    refine hCS.trans ?_
    rw [le_div_iff₀ ht0]
    have := mul_le_mul_of_nonneg_left hAMGM hdR.le
    have e : (d:ℝ) * ((d:ℝ) * t⁻¹) * t = (d:ℝ)^2 := by field_simp
    nlinarith
  have hGG : (lam:ℝ) * (∏ i, (1 + x i)⁻¹) / (1 + (lam:ℝ) * ∏ i, (1 + x i)⁻¹) =
      (lam:ℝ) / (t^d + lam) := by
    rw [hG, htd]; field_simp
  rw [hGG]
  clear_value t
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
  have hlc0 : (0:ℝ) < (criticalFugacity Δ : ℝ) := by exact_mod_cast hcpos
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · obtain rfl : d = 1 := by omega
    have k1 : (lam:ℝ) / (t^1 + lam) ≤ lam / (1 + lam) :=
      div_le_div_of_nonneg_left hlamR.le (by positivity) (by rw [pow_one]; linarith)
    have k2 : ((1:ℕ):ℝ)^2 * (t-1)/t ≤ 1 := by
      rw [div_le_one ht0]; simp
    have k3 : (lam:ℝ) / (1 + lam) ≤ lam * (1 + (criticalFugacity Δ : ℝ)) /
        ((criticalFugacity Δ : ℝ) * (1 + lam)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have k4 : (0:ℝ) ≤ ((1:ℕ):ℝ)^2 * (t-1)/t := by
      have : 0 ≤ t - 1 := by linarith
      positivity
    calc (lam:ℝ) / (t^1 + lam) * (((1:ℕ):ℝ)^2 * (t-1)/t) ≤ lam / (1 + lam) * 1 :=
          mul_le_mul k1 k2 k4 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact k3
  · have hLc : (criticalFugacity Δ : ℝ) ≤ ((criticalFugacity (d+1) : ℚ) : ℝ) := by
      exact_mod_cast MA_cf_anti (d+1) Δ (by omega) (by omega)
    exact MA_main_real d hd2 lam _ _ t hlamR hlcR hLc (MA_cf_real d (by omega)) ht1

lemma L7_partial {d : ℕ} (lam : ℝ) (hl : 0 ≤ lam) (y : Fin d → ℝ) (i : Fin d) :
    partialD i (Fd lam) y =
      -((Real.sqrt lam * ∏ j, (Real.cosh (y j))⁻¹) * Real.tanh (y i)) /
        Real.sqrt (1 + (Real.sqrt lam * ∏ j, (Real.cosh (y j))⁻¹) ^ 2) := by
  set K : ℝ := Real.sqrt lam * ∏ j ∈ Finset.univ.erase i, (Real.cosh (y j))⁻¹ with hK
  have hfun : (fun w => Fd lam (Function.update y i w)) =
      fun w => Real.arsinh (K * (Real.cosh w)⁻¹) := by
    funext w
    unfold Fd
    congr 1
    have : (fun j => (Real.cosh (Function.update y i w j))⁻¹) =
        Function.update (fun j => (Real.cosh (y j))⁻¹) i ((Real.cosh w)⁻¹) := by
      funext j; by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [this, Finset.prod_update_of_mem (Finset.mem_univ i), hK]
    rw [Finset.sdiff_singleton_eq_erase]; ring
  have hA : Real.sqrt lam * ∏ j, (Real.cosh (y j))⁻¹ = K * (Real.cosh (y i))⁻¹ := by
    rw [hK, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; ring
  unfold partialD
  rw [hfun, hA]
  have hc : Real.cosh (y i) ≠ 0 := (Real.cosh_pos _).ne'
  have h1 : HasDerivAt (fun w => (Real.cosh w)⁻¹)
      (-(Real.sinh (y i)) / Real.cosh (y i) ^ 2) (y i) := by
    have := (Real.hasDerivAt_cosh (y i)).inv hc
    exact this
  have h2 := (h1.const_mul K)
  have h3 := (Real.hasDerivAt_arsinh (K * (Real.cosh (y i))⁻¹)).comp (y i) h2
  have h4 : HasDerivAt (fun w => Real.arsinh (K * (Real.cosh w)⁻¹))
      ((√(1 + (K * (Real.cosh (y i))⁻¹) ^ 2))⁻¹ * (K * (-Real.sinh (y i) / Real.cosh (y i) ^ 2)))
      (y i) := h3
  rw [h4.deriv, Real.tanh_eq_sinh_div_cosh]
  field_simp

lemma L7_sum_le (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (d : ℕ) (hd : d ≤ Δ - 1)
    (y : Fin d → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (∑ i, |partialD i (Fd (lam : ℝ)) y|) ^ 2 ≤
      (lam:ℝ) * (1 + (criticalFugacity Δ : ℝ)) / ((criticalFugacity Δ : ℝ) * (1 + (lam:ℝ))) := by
  have hl0 : (0:ℝ) < (lam:ℝ) := by exact_mod_cast hs.2.1
  set A : ℝ := Real.sqrt (lam:ℝ) * ∏ j, (Real.cosh (y j))⁻¹ with hAdef
  have hA0 : 0 ≤ A := by
    rw [hAdef]; exact mul_nonneg (Real.sqrt_nonneg _)
      (Finset.prod_nonneg fun j _ => (inv_pos.2 (Real.cosh_pos _)).le)
  have hsq : 0 < Real.sqrt (1 + A ^ 2) := Real.sqrt_pos.2 (by positivity)
  have htanh : ∀ i, 0 ≤ Real.tanh (y i) := fun i => by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (hy i)) (Real.cosh_pos _).le
  have habs : ∀ i, |partialD i (Fd (lam : ℝ)) y| = A / Real.sqrt (1 + A ^ 2) * Real.tanh (y i) := by
    intro i
    rw [L7_partial _ hl0.le, ← hAdef, neg_div, abs_neg, abs_of_nonneg (by
      have := htanh i; positivity)]
    ring
  simp_rw [habs]
  rw [← Finset.mul_sum, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  set x : Fin d → ℝ := fun i => Real.sinh (y i) ^ 2 with hxdef
  have hx0 : ∀ i, 0 ≤ x i := fun i => sq_nonneg _
  have hcx : ∀ i, 1 + x i = Real.cosh (y i) ^ 2 := fun i => by
    simp only [hxdef]; rw [Real.cosh_sq]; ring
  have hc := L7_contraction_R Δ lam hs d hd x hx0
  have hG : (lam : ℝ) * ∏ i, (1 + x i)⁻¹ = A ^ 2 := by
    rw [hAdef, mul_pow, Real.sq_sqrt hl0.le, ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    rw [hcx, inv_pow]
  have ht : ∀ i, Real.sqrt (x i / (1 + x i)) = Real.tanh (y i) := fun i => by
    rw [hcx, Real.tanh_eq_sinh_div_cosh, hxdef]
    simp only
    rw [← div_pow, Real.sqrt_sq]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (hy i)) (Real.cosh_pos _).le
  simp_rw [hG, ht] at hc
  exact hc

lemma L7_rhobar (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) :
    let P := (Δ - 1) ^ (Δ - 1)
    let Q := (Δ - 2) ^ Δ
    let a := lam.num.natAbs
    let b := lam.den
    ((P * (a + b) + a * Q + a * P : ℕ) : ℚ) / ((2 * P * (a + b) : ℕ) : ℚ) =
      (1 + lam * (1 + criticalFugacity Δ) / (criticalFugacity Δ * (1 + lam))) / 2 := by
  intro P Q a b
  obtain ⟨h3, hl0, hlc⟩ := hs
  have hP : (0:ℚ) < (P:ℚ) := by
    have : 0 < Δ - 1 := by omega
    exact_mod_cast pow_pos this _
  have hQ : (0:ℚ) < (Q:ℚ) := by
    have : 0 < Δ - 2 := by omega
    exact_mod_cast pow_pos this _
  have hcf : criticalFugacity Δ = (P:ℚ) / Q := by
    unfold criticalFugacity; simp [P, Q]
  have ha : (a:ℚ) = lam.num := by
    simp only [a]; rw [Nat.cast_natAbs]; simp [abs_of_pos (Rat.num_pos.2 hl0)]
  have hb : (0:ℚ) < (b:ℚ) := by exact_mod_cast lam.den_pos
  have hlam : lam = (a:ℚ) / b := by rw [ha]; simp [b, Rat.num_div_den]
  rw [hcf, hlam]
  have ha0 : (0:ℚ) < a := by rw [ha]; exact_mod_cast Rat.num_pos.2 hl0
  push_cast
  field_simp
  ring

end L7Aux

open HardCoreLocalSampling.Local in
theorem solution :
    ∃ compute : ℕ × RatCode → RatCode, Computable compute ∧
      ∀ (Delta : ℕ) (lam : ℚ), Standing Delta lam →
        IsContractionConstant Delta lam (ratOfCode (compute (Delta, codeOfRat lam))) := by
  refine ⟨fun x => (0, (x.1 - 1) ^ (x.1 - 1) * (x.2.2.1 + x.2.2.2) + x.2.2.1 * (x.1 - 2) ^ x.1 +
      x.2.2.1 * (x.1 - 1) ^ (x.1 - 1), 2 * (x.1 - 1) ^ (x.1 - 1) * (x.2.2.1 + x.2.2.2)), ?_, ?_⟩
  · have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    have h1 : Primrec fun x : ℕ × RatCode => x.1 := Primrec.fst
    have ha : Primrec fun x : ℕ × RatCode => x.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hb : Primrec fun x : ℕ × RatCode => x.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hm1 : Primrec fun x : ℕ × RatCode => x.1 - 1 :=
      Primrec.nat_sub.comp h1 (Primrec.const 1)
    have hm2 : Primrec fun x : ℕ × RatCode => x.1 - 2 :=
      Primrec.nat_sub.comp h1 (Primrec.const 2)
    have hP : Primrec fun x : ℕ × RatCode => (x.1 - 1) ^ (x.1 - 1) := hpow.comp hm1 hm1
    have hQ : Primrec fun x : ℕ × RatCode => (x.1 - 2) ^ x.1 := hpow.comp hm2 h1
    have hs : Primrec fun x : ℕ × RatCode => x.2.2.1 + x.2.2.2 := Primrec.nat_add.comp ha hb
    have hN : Primrec fun x : ℕ × RatCode => (x.1 - 1) ^ (x.1 - 1) * (x.2.2.1 + x.2.2.2) +
        x.2.2.1 * (x.1 - 2) ^ x.1 + x.2.2.1 * (x.1 - 1) ^ (x.1 - 1) :=
      Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hP hs)
        (Primrec.nat_mul.comp ha hQ)) (Primrec.nat_mul.comp ha hP)
    have hD : Primrec fun x : ℕ × RatCode => 2 * (x.1 - 1) ^ (x.1 - 1) * (x.2.2.1 + x.2.2.2) :=
      Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hP) hs
    exact (Primrec.pair (Primrec.const 0) (Primrec.pair hN hD)).to_comp
  · intro Δ lam hs
    have hval := L7Aux.L7_rhobar Δ lam hs
    have hr : ratOfCode (0, (Δ - 1) ^ (Δ - 1) * (lam.num.natAbs + lam.den) +
        lam.num.natAbs * (Δ - 2) ^ Δ + lam.num.natAbs * (Δ - 1) ^ (Δ - 1),
        2 * (Δ - 1) ^ (Δ - 1) * (lam.num.natAbs + lam.den)) =
        (1 + lam * (1 + criticalFugacity Δ) / (criticalFugacity Δ * (1 + lam))) / 2 := by
      rw [← hval]; simp [ratOfCode]
    simp only [codeOfRat]
    rw [hr]
    obtain ⟨h3, hl0, hlc⟩ := hs
    have hc : 0 < criticalFugacity Δ := L7Aux.MA_cf_pos Δ h3
    set r2 : ℚ := lam * (1 + criticalFugacity Δ) / (criticalFugacity Δ * (1 + lam)) with hr2
    have hr20 : 0 < r2 := by positivity
    have hr21 : r2 < 1 := by
      rw [hr2, div_lt_one (by positivity)]; nlinarith
    refine ⟨by linarith, by linarith, fun d hd y hy => ?_⟩
    have hsum := L7Aux.L7_sum_le Δ lam ⟨h3, hl0, hlc⟩ d hd y hy
    have hS0 : 0 ≤ ∑ i, |partialD i (Fd (lam : ℝ)) y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hr2R : ((r2 : ℚ) : ℝ) = (lam:ℝ) * (1 + (criticalFugacity Δ : ℝ)) /
        ((criticalFugacity Δ : ℝ) * (1 + (lam:ℝ))) := by rw [hr2]; push_cast; ring
    rw [← hr2R] at hsum
    have hr2R0 : (0:ℝ) < (r2:ℝ) := by exact_mod_cast hr20
    have hr2R1 : (r2:ℝ) < 1 := by exact_mod_cast hr21
    have hbar : (r2:ℝ) ≤ ((1 + (r2:ℝ)) / 2) ^ 2 := by nlinarith [sq_nonneg (1 - (r2:ℝ))]
    have key := hsum.trans hbar
    have hb0 : (0:ℝ) ≤ (1 + (r2:ℝ)) / 2 := by linarith
    have := (pow_le_pow_iff_left₀ hS0 hb0 (by norm_num : (2:ℕ) ≠ 0)).1 key
    push_cast
    exact this
