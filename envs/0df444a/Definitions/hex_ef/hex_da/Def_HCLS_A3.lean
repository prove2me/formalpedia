-- Prove2me | Definitions.hex_ef.hex_da.Def_HCLS_A3
-- name    : HCLS_A3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:09:16.084144+00:00
-- url     : https://prove2.me/theorems/efda1891-c72b-5714-b226-b1b87e24b70b
-- title:
--   HCLS library A3: contraction and local budget
-- statement:
--   Library unit A3 for the hard-core local sampler: the odds-form contraction inequality below the uniqueness threshold, the potential contraction for the recursion, and the arithmetic facts on the parameters, the centers' scales and the local budget of the rational factory (sign mass plus tail mass at most one, expected offspring at most one minus half the gap).
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_6d.hex_89.Def_HCLS_A1

section
namespace HCLS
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

theorem rho2_bounds (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) :
    0 < rho2Q Δ lam ∧ rho2Q Δ lam < 1 := by
  obtain ⟨h3, hl0, hlc⟩ := hs
  have hc := MA_cf_pos Δ h3
  unfold rho2Q lcQ
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  nlinarith

lemma MA_rho2_real (Δ : ℕ) (lam : ℚ) :
    (rho2Q Δ lam : ℝ) = (lam:ℝ) * (1 + (criticalFugacity Δ : ℝ)) /
      ((criticalFugacity Δ : ℝ) * (1 + (lam:ℝ))) := by
  unfold rho2Q lcQ; push_cast; ring

lemma MA_cf_real (d : ℕ) (hd : 1 ≤ d) :
    ((criticalFugacity (d+1) : ℚ) : ℝ) = (d:ℝ)^d/((d:ℝ)-1)^(d+1) := by
  unfold criticalFugacity
  have e1 : d+1-1 = d := by omega
  have e2 : d+1-2 = d-1 := by omega
  rw [e1, e2]; push_cast [Nat.cast_sub hd]; ring

theorem contraction_R (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (d : ℕ) (hd : d ≤ Δ - 1)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Gmap (lam : ℝ) x / (1 + Gmap (lam : ℝ) x) * (∑ i, Real.sqrt (x i / (1 + x i))) ^ 2 ≤
      (rho2Q Δ lam : ℝ) := by
  have hρ := rho2_bounds Δ lam hs
  have hρR : (0:ℝ) < (rho2Q Δ lam : ℝ) := by exact_mod_cast hρ.1
  obtain ⟨h3, hl0, hlc⟩ := hs
  have hlamR : (0:ℝ) < (lam:ℝ) := by exact_mod_cast hl0
  have hcpos := MA_cf_pos Δ h3
  have hlcR : (lam:ℝ) < (criticalFugacity Δ : ℝ) := by exact_mod_cast hlc
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · subst hd0; simp; exact hρ.1.le

  set P : ℝ := ∏ i, (1 + x i) with hPdef
  have hP1 : 1 ≤ P := by
    calc (1:ℝ) = ∏ _i : Fin d, (1:ℝ) := by simp
      _ ≤ P := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => by linarith [hx i])
  have hP0 : 0 < P := by linarith
  have hG : Gmap (lam:ℝ) x = (lam:ℝ) / P := by
    unfold Gmap; rw [Finset.prod_inv_distrib, div_eq_mul_inv]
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
  have hGG : Gmap (lam:ℝ) x / (1 + Gmap (lam:ℝ) x) = (lam:ℝ) / (t^d + lam) := by
    rw [hG, htd]; field_simp
  rw [hGG]
  clear_value t
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
  rw [MA_rho2_real]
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

lemma MA_cosh_phi (z : ℝ) (hz : 0 ≤ z) : Real.cosh (phi z) ^ 2 = 1 + z := by
  unfold phi; rw [Real.cosh_sq', Real.sinh_arsinh, Real.sq_sqrt hz]

lemma MA_phi_G {d : ℕ} (lam : ℝ) (hl : 0 ≤ lam) (z : Fin d → ℝ) (hz : ∀ i, 0 ≤ z i) :
    phi (Gmap lam z) = Real.arsinh (Real.sqrt lam * (∏ i, Real.cosh (phi (z i)))⁻¹) := by
  unfold Gmap
  conv_lhs => unfold phi
  congr 1
  have hE : 0 < ∏ i, Real.cosh (phi (z i)) := Finset.prod_pos (fun i _ => Real.cosh_pos _)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt lam * (∏ i, Real.cosh (phi (z i)))⁻¹)]
  congr 1
  rw [mul_pow, Real.sq_sqrt hl, inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  simp only [MA_cosh_phi _ (hz _)]

theorem phi_contraction (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (d : ℕ) (hd : d ≤ Δ - 1)
    (x x' : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ i, |phi (x i) - phi (x' i)| ≤ M) :
    |phi (Gmap (lam : ℝ) x) - phi (Gmap (lam : ℝ) x')| ≤ (rhobQ Δ lam : ℝ) * M := by
  have hρ := rho2_bounds Δ lam hs
  have hρR : (0:ℝ) < (rho2Q Δ lam : ℝ) := by exact_mod_cast hρ.1
  have hl0 : (0:ℝ) ≤ (lam:ℝ) := by exact_mod_cast hs.2.1.le
  set y : Fin d → ℝ := fun i => phi (x i) with hy
  set y' : Fin d → ℝ := fun i => phi (x' i) with hy'
  set c : ℝ := Real.sqrt lam with hc
  let p : ℝ → Fin d → ℝ := fun s i => y' i + s * (y i - y' i)
  let Sf : ℝ → ℝ := fun s => ∑ i, Real.log (Real.cosh (p s i))
  let g : ℝ → ℝ := fun s => Real.arsinh (c * Real.exp (-Sf s))
  have hexp : ∀ s, Real.exp (-Sf s) = (∏ i, Real.cosh (p s i))⁻¹ := by
    intro s
    simp only [Sf]
    rw [Real.exp_neg, Real.exp_sum]
    congr 1; apply Finset.prod_congr rfl; intro i _; exact Real.exp_log (Real.cosh_pos _)
  have hg1 : g 1 = phi (Gmap lam x) := by
    rw [MA_phi_G _ hl0 x hx]; simp only [g]; rw [hexp]; simp [p, y, c]
  have hg0 : g 0 = phi (Gmap lam x') := by
    rw [MA_phi_G _ hl0 x' hx']; simp only [g]; rw [hexp]; simp [p, y', c]
  set T : ℝ → Fin d → ℝ := fun s i => Real.sinh (p s i) / Real.cosh (p s i) with hTdef
  set g' : ℝ → ℝ := fun s => (Real.sqrt (1 + (c * Real.exp (-Sf s))^2))⁻¹ *
    (c * Real.exp (-Sf s) * -(∑ i, T s i * (y i - y' i))) with hg'def
  have hder : ∀ s, HasDerivAt g (g' s) s := by
    intro s
    have hp : ∀ i, HasDerivAt (fun s => p s i) (y i - y' i) s := by
      intro i
      exact (((hasDerivAt_id s).mul_const (y i - y' i)).const_add (y' i)).congr_deriv (by simp)
    have hlog : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        HasDerivAt (fun s => Real.log (Real.cosh (p s i))) (T s i * (y i - y' i)) s := by
      intro i _
      have hc' : HasDerivAt (fun s => Real.cosh (p s i)) (Real.sinh (p s i) * (y i - y' i)) s :=
        (hp i).cosh
      have := hc'.log (Real.cosh_pos (p s i)).ne'
      exact this.congr_deriv (by rw [hTdef]; dsimp only; ring)
    have hS : HasDerivAt Sf (∑ i, T s i * (y i - y' i)) s := HasDerivAt.fun_sum hlog
    have := ((hS.neg).exp.const_mul c).arsinh
    exact this.congr_deriv (by rw [hg'def, smul_eq_mul]; simp only [Pi.neg_apply]; ring)
  have hbound : ∀ s, |g' s| ≤ (rhobQ Δ lam : ℝ) * M := by
    intro s
    set Q := c * Real.exp (-Sf s) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    set W := Q / Real.sqrt (1 + Q^2) with hW
    have hW0 : 0 ≤ W := by positivity
    have hg's : |g' s| = W * |∑ i, T s i * (y i - y' i)| := by
      rw [hg'def]; dsimp only
      rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_nonneg hQ0,
        abs_of_nonneg (Real.sqrt_nonneg _), hW]
      ring
    have hsum : |∑ i, T s i * (y i - y' i)| ≤ (∑ i, |T s i|) * M := by
      calc _ ≤ ∑ i, |T s i * (y i - y' i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |T s i| * M := Finset.sum_le_sum (fun i _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _))
        _ = _ := by rw [Finset.sum_mul]
    set z : Fin d → ℝ := fun i => Real.sinh (p s i) ^ 2 with hzdef
    have hz : ∀ i, 0 ≤ z i := fun i => sq_nonneg _
    have hTz : ∀ i, Real.sqrt (z i / (1 + z i)) = |T s i| := by
      intro i
      rw [hTdef, hzdef]; dsimp only
      rw [← Real.cosh_sq', ← div_pow, Real.sqrt_sq_eq_abs]
    have hQ2 : Q^2 = Gmap lam z := by
      rw [hQ, mul_pow, hc, Real.sq_sqrt hl0, hexp, inv_pow, ← Finset.prod_pow]
      unfold Gmap; rw [Finset.prod_inv_distrib]
      simp [hzdef, Real.cosh_sq']
    have hW2 : W^2 = Gmap lam z / (1 + Gmap lam z) := by
      rw [hW, div_pow, Real.sq_sqrt (by positivity), hQ2]
    have hK := contraction_R Δ lam hs d hd z hz
    rw [← hW2, Finset.sum_congr rfl (fun i _ => hTz i)] at hK
    have hrb : 0 ≤ (rhobQ Δ lam : ℝ) := by
      unfold rhobQ; push_cast; linarith
    have hK2 : (W * ∑ i, |T s i|)^2 ≤ (rhobQ Δ lam : ℝ)^2 := by
      rw [mul_pow]; refine hK.trans ?_; unfold rhobQ; push_cast
      nlinarith [sq_nonneg (1 - (rho2Q Δ lam : ℝ))]
    have hK' : W * ∑ i, |T s i| ≤ (rhobQ Δ lam : ℝ) :=
      (pow_le_pow_iff_left₀ (by positivity) hrb two_ne_zero).1 hK2
    calc |g' s| = W * |∑ i, T s i * (y i - y' i)| := hg's
      _ ≤ W * ((∑ i, |T s i|) * M) := mul_le_mul_of_nonneg_left hsum hW0
      _ = (W * ∑ i, |T s i|) * M := by ring
      _ ≤ (rhobQ Δ lam : ℝ) * M := mul_le_mul_of_nonneg_right hK' hM0
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g) (f' := g')
    (C := (rhobQ Δ lam : ℝ) * M)
    (fun s _ => (hder s).hasDerivWithinAt) (fun s _ => by rw [Real.norm_eq_abs]; exact hbound s)
  rw [hg1, hg0, Real.norm_eq_abs] at hmvt
  exact hmvt

end HCLS

end

section
namespace HCLS
open HardCoreLocalSampling.Local

lemma mc_one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (x : ι → ℚ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - x i) ∧ ∏ i ∈ s, (1 - x i) ≤ 1 ∧ 1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    obtain ⟨p0, p1, p2⟩ := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have a0 := h0 a (Finset.mem_insert_self a s)
    have a1 := h1 a (Finset.mem_insert_self a s)
    refine ⟨mul_nonneg (by linarith) p0, ?_, ?_⟩
    · nlinarith
    · nlinarith

lemma mc_scale_facts (k r : ℕ) :
    2 * r ≤ scaleS k r ∧ scaleS k r ≤ 2 * r + 2 ^ k ∧ scaleS k r ^ 2 ≤ 4 * r * (2 ^ k + r) ∧
      4 * r * (2 ^ k + r) < (scaleS k r + 1) ^ 2 := by
  unfold scaleS
  generalize 2 ^ k = K
  refine ⟨Nat.le_sqrt.2 (by nlinarith [Nat.zero_le (r * K)]), ?_, Nat.sqrt_le' _,
    Nat.lt_succ_sqrt' _⟩
  calc Nat.sqrt (4 * r * (K + r)) ≤ Nat.sqrt ((2 * r + K) ^ 2) :=
        Nat.sqrt_le_sqrt (by nlinarith [Nat.zero_le (r * K), Nat.zero_le (K * K)])
    _ = 2 * r + K := Nat.sqrt_eq' _

lemma mc_params (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) :
    0 < gQ Δ lam ∧ gQ Δ lam ≤ 1 / 2 ∧ 0 < RloQ Δ lam ∧ RloQ Δ lam < 1 ∧ 0 < etaQ Δ lam ∧
      etaQ Δ lam * 384 ≤ RloQ Δ lam ∧ etaQ Δ lam * Δ * 64 ≤ gQ Δ lam ∧
      deltaQ Δ lam = gQ Δ lam * etaQ Δ lam * RloQ Δ lam / 8 ∧
      rhobQ Δ lam = 1 - gQ Δ lam ∧ 0 < rho2Q Δ lam ∧ rho2Q Δ lam ≤ rhobQ Δ lam ^ 2 ∧
      1 / (2 : ℚ) ^ kP Δ lam * 32 ≤ gQ Δ lam * RloQ Δ lam ∧ 0 < deltaYQ Δ lam := by
  obtain ⟨h2a, h2b⟩ := rho2_bounds Δ lam hs
  obtain ⟨hΔ, hl0, -⟩ := hs
  have hΔq : (3 : ℚ) ≤ Δ := by exact_mod_cast hΔ
  have hg : gQ Δ lam = (1 - rho2Q Δ lam) / 2 := by unfold gQ rhobQ; ring
  have hpow : 1 + lam ≤ (1 + lam) ^ Δ := by
    calc 1 + lam = (1 + lam) ^ 1 := by ring
    _ ≤ (1 + lam) ^ Δ := pow_le_pow_right₀ (by linarith) (by omega)
  have hR0 : 0 < RloQ Δ lam := by unfold RloQ; positivity
  have hR1 : RloQ Δ lam < 1 := by unfold RloQ; rw [div_lt_one (by positivity)]; linarith
  have hg0 : 0 < gQ Δ lam := by rw [hg]; linarith
  have hg1 : gQ Δ lam ≤ 1 / 2 := by rw [hg]; linarith
  have he : 0 < etaQ Δ lam := by unfold etaQ; positivity
  have heq : etaQ Δ lam * (64 * Δ * (1 + lam)) = gQ Δ lam * RloQ Δ lam := by
    unfold etaQ; field_simp
  have hgR : gQ Δ lam * RloQ Δ lam ≤ RloQ Δ lam / 2 := by nlinarith
  have hgR' : gQ Δ lam * RloQ Δ lam ≤ gQ Δ lam := by nlinarith
  have he1 : etaQ Δ lam * 384 ≤ RloQ Δ lam := by
    nlinarith [mul_nonneg he.le (sub_nonneg.2 hΔq), mul_pos he hl0,
      mul_nonneg (mul_pos he hl0).le (by linarith : (0:ℚ) ≤ Δ)]
  have he2 : etaQ Δ lam * Δ * 64 ≤ gQ Δ lam := by
    nlinarith [mul_nonneg (mul_pos he hl0).le (by linarith : (0:ℚ) ≤ Δ)]
  have hd : 0 < deltaQ Δ lam := by unfold deltaQ; positivity
  have hdy : 0 < deltaYQ Δ lam := by unfold deltaYQ; positivity
  have hd1 : deltaQ Δ lam ≤ 1 / 8 := by
    unfold deltaQ
    have : gQ Δ lam * etaQ Δ lam ≤ 1 := by nlinarith
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hdy1 : deltaYQ Δ lam ≤ 1 / 16 := by
    unfold deltaYQ
    rw [div_le_iff₀ (by positivity)]; nlinarith
  set A := deltaYQ Δ lam * gQ Δ lam * RloQ Δ lam with hA
  have hA0 : 0 < A := by positivity
  have hk1 : 2 / A ≤ (kP Δ lam : ℚ) := by
    unfold kP
    push_cast
    have := Nat.le_ceil (2 / (deltaYQ Δ lam * gQ Δ lam * RloQ Δ lam))
    linarith
  have hk2 : (kP Δ lam : ℚ) ≤ 2 ^ kP Δ lam := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have hkA : 2 ≤ (2 : ℚ) ^ kP Δ lam * A := by
    rw [div_le_iff₀ hA0] at hk1; nlinarith
  have hK : 1 / (2 : ℚ) ^ kP Δ lam * 32 ≤ gQ Δ lam * RloQ Δ lam := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : A * 16 ≤ gQ Δ lam * RloQ Δ lam := by
      rw [hA]; have := mul_pos hg0 hR0; nlinarith
    nlinarith
  refine ⟨hg0, hg1, hR0, hR1, he, he1, he2, rfl, by unfold gQ; ring, h2a, ?_, hK, hdy⟩
  unfold rhobQ; nlinarith [sq_nonneg (1 - rho2Q Δ lam)]

theorem params_facts (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) :
    0 < gQ Δ lam ∧ gQ Δ lam ≤ 1 / 2 ∧ 0 < RloQ Δ lam ∧ RloQ Δ lam < 1 ∧ 0 < etaQ Δ lam ∧
      0 < deltaQ Δ lam ∧ 0 < deltaYQ Δ lam ∧ 1 ≤ hP Δ lam ∧ 1 ≤ kP Δ lam := by
  obtain ⟨hg0, hg1, hR0, hR1, he, -, -, hδ, -, -, -, -, hdy⟩ := mc_params Δ lam hs
  refine ⟨hg0, hg1, hR0, hR1, he, ?_, hdy, by unfold hP; omega, by unfold kP; omega⟩
  rw [hδ]; positivity

theorem center_scale (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (r : ℕ)
    (hr : (RloQ Δ lam / 2 : ℚ) ≤ (r : ℚ) / 2 ^ kP Δ lam ∧ (r : ℚ) / 2 ^ kP Δ lam ≤ lam) :
    0 < scaleS (kP Δ lam) r ∧ deltaQ Δ lam ≤ etaDQ (etaQ Δ lam) (kP Δ lam) r ∧
      etaDQ (etaQ Δ lam) (kP Δ lam) r ≤ (r : ℚ) / 2 ^ kP Δ lam ∧
      0 < xQ (etaQ Δ lam) (kP Δ lam) r ∧ xQ (etaQ Δ lam) (kP Δ lam) r ≤ 1 / 2 := by
  obtain ⟨hg0, hg1, hR0, hR1, he0, he1, -, hδ, -, -, -, -, -⟩ := mc_params Δ lam hs
  obtain ⟨hS1, hS2, -, -⟩ := mc_scale_facts (kP Δ lam) r
  set k := kP Δ lam
  set η := etaQ Δ lam
  have hKpos : (0 : ℚ) < 2 ^ k := by positivity
  have hS1' : (2 : ℚ) * r ≤ scaleS k r := by exact_mod_cast hS1
  have hS2' : (scaleS k r : ℚ) ≤ 2 * r + 2 ^ k := by exact_mod_cast hS2
  obtain ⟨hr1, -⟩ := hr
  have hrK : RloQ Δ lam / 2 * 2 ^ k ≤ r := by rwa [le_div_iff₀ hKpos] at hr1
  have hrpos : (0 : ℚ) < r := by nlinarith
  have hSpos : (0 : ℚ) < scaleS k r := by linarith
  refine ⟨by exact_mod_cast hSpos, ?_, ?_, ?_, ?_⟩
  · unfold etaDQ
    rw [hδ, le_div_iff₀ hKpos]
    have h1 : η * (RloQ Δ lam * 2 ^ k) ≤ η * scaleS k r :=
      mul_le_mul_of_nonneg_left (by linarith) he0.le
    have h2 : gQ Δ lam * η * RloQ Δ lam / 8 * 2 ^ k ≤ η * (RloQ Δ lam * 2 ^ k) := by
      have : 0 ≤ η * (RloQ Δ lam * 2 ^ k) := by positivity
      nlinarith
    linarith
  · unfold etaDQ
    rw [div_le_div_iff_of_pos_right hKpos]
    have h1 : η * scaleS k r ≤ η * (2 * r + 2 ^ k) := mul_le_mul_of_nonneg_left hS2' he0.le
    have h2 : η * 2 ^ k * 384 ≤ RloQ Δ lam * 2 ^ k := by nlinarith
    nlinarith
  · unfold xQ; positivity
  · unfold xQ
    rw [div_le_iff₀ (by positivity)]
    have h1 : η * scaleS k r ≤ η * (2 * r + 2 ^ k) := mul_le_mul_of_nonneg_left hS2' he0.le
    nlinarith

lemma mc_key (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) {d : ℕ} (r : ℕ) (rs : Fin d → ℕ)
    (hr : (RloQ Δ lam / 2 : ℚ) ≤ (r : ℚ) / 2 ^ kP Δ lam ∧ (r : ℚ) / 2 ^ kP Δ lam ≤ lam)
    (hstar : |RstarQ lam (kP Δ lam) rs - (r : ℚ) / 2 ^ kP Δ lam| ≤ deltaQ Δ lam) :
    4 * RstarQ lam (kP Δ lam) rs * (1 + RstarQ lam (kP Δ lam) rs) * ((2 : ℚ) ^ kP Δ lam) ^ 2 ≤
      (1 + gQ Δ lam / 8) ^ 2 * (scaleS (kP Δ lam) r : ℚ) ^ 2 := by
  obtain ⟨hg0, hg1, hR0, hR1, he0, he1, -, hδ, -, -, -, hK, -⟩ := mc_params Δ lam hs
  obtain ⟨hS1, -, -, hS4⟩ := mc_scale_facts (kP Δ lam) r
  have hl0 := hs.2.1
  set k := kP Δ lam
  set g := gQ Δ lam
  set Rl := RloQ Δ lam
  set η := etaQ Δ lam
  set R := RstarQ lam k rs
  set K : ℚ := 2 ^ k with hKdef
  have hKpos : (0 : ℚ) < K := by positivity
  have hS1' : (2 : ℚ) * r ≤ scaleS k r := by exact_mod_cast hS1
  have hS4' : 4 * (r : ℚ) * (K + r) < ((scaleS k r : ℚ) + 1) ^ 2 := by
    rw [hKdef]; exact_mod_cast hS4
  have hrK : Rl / 2 * K ≤ r := by rw [← le_div_iff₀ hKpos]; exact hr.1
  have hR : 0 ≤ R := by
    simp only [R, RstarQ]
    exact mul_nonneg hl0.le (Finset.prod_nonneg fun i _ => by positivity)
  set e := g / 32 with he
  have he0 : 0 ≤ e := by positivity

  have hRle : R ≤ r / K + deltaQ Δ lam := by
    have := (abs_le.1 hstar).2; linarith
  have hδρ : deltaQ Δ lam * K ≤ r * e := by
    rw [hδ, he]
    have h1 : g * η * Rl / 8 * K ≤ g * (Rl / 2 * K) / 32 := by
      have : 0 ≤ g * Rl * K := by positivity
      nlinarith
    have h2 : g * (Rl / 2 * K) / 32 ≤ g * r / 32 := by
      have := mul_le_mul_of_nonneg_left hrK hg0.le; linarith
    linarith
  have hX : R * K ≤ r * (1 + e) := by
    have := mul_le_mul_of_nonneg_right hRle hKpos.le
    rw [add_mul, div_mul_cancel₀ _ hKpos.ne'] at this
    linarith
  have hX0 : 0 ≤ R * K := by positivity
  have hstepA : 4 * R * (1 + R) * K ^ 2 = 4 * (R * K) * (K + R * K) := by ring
  have hstepB : 4 * (R * K) * (K + R * K) ≤ 4 * (r * (1 + e)) * (K + r * (1 + e)) := by
    have h1 : K + R * K ≤ K + r * (1 + e) := by linarith
    have h2 : 0 ≤ K + R * K := by positivity
    have := mul_le_mul hX h1 h2 (by positivity)
    nlinarith
  have hstepC : 4 * (r * (1 + e)) * (K + r * (1 + e)) ≤ (1 + e) ^ 2 * (4 * r * (K + r)) := by
    have : 0 ≤ (r : ℚ) * (1 + e) * (e * K) := by positivity
    nlinarith
  have hSe : 1 ≤ e * scaleS k r := by
    rw [he]
    have h1 : Rl * K ≤ scaleS k r := by linarith
    have h2 : g * Rl * K ≤ g * scaleS k r := by
      have := mul_le_mul_of_nonneg_left h1 hg0.le; linarith
    have h3 : 1 / K * 32 * K = 32 := by field_simp
    have h4 : 32 ≤ g * Rl * K := by
      have := mul_le_mul_of_nonneg_right hK hKpos.le
      rw [h3] at this; linarith
    linarith
  have hstepD : ((scaleS k r : ℚ) + 1) ^ 2 ≤ (1 + e) ^ 2 * (scaleS k r : ℚ) ^ 2 := by
    have h0 : (0 : ℚ) ≤ scaleS k r + 1 := by positivity
    have h1 : (scaleS k r : ℚ) + 1 ≤ (1 + e) * scaleS k r := by linarith
    have := pow_le_pow_left₀ h0 h1 2
    rw [mul_pow] at this; exact this
  have hee : (1 + e) ^ 2 ≤ 1 + g / 8 := by rw [he]; nlinarith
  have hee0 : 0 ≤ (1 + e) ^ 2 := by positivity
  calc 4 * R * (1 + R) * K ^ 2 ≤ (1 + e) ^ 2 * (4 * r * (K + r)) := by
        rw [hstepA]; exact hstepB.trans hstepC
    _ ≤ (1 + e) ^ 2 * ((1 + e) ^ 2 * (scaleS k r : ℚ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hS4'.le.trans hstepD) hee0
    _ = ((1 + e) ^ 2) ^ 2 * (scaleS k r : ℚ) ^ 2 := by ring
    _ ≤ (1 + g / 8) ^ 2 * (scaleS k r : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hee0 hee 2) (by positivity)

lemma mc_T_bound (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (d : ℕ) (hd : d ≤ Δ - 1)
    (r : ℕ) (rs : Fin d → ℕ)
    (hr : (RloQ Δ lam / 2 : ℚ) ≤ (r : ℚ) / 2 ^ kP Δ lam ∧ (r : ℚ) / 2 ^ kP Δ lam ≤ lam)
    (hstar : |RstarQ lam (kP Δ lam) rs - (r : ℚ) / 2 ^ kP Δ lam| ≤ deltaQ Δ lam) :
    c1Q (etaQ Δ lam) lam (kP Δ lam) r rs * ∑ i, xQ (etaQ Δ lam) (kP Δ lam) (rs i) ≤
      rhobQ Δ lam * (1 + gQ Δ lam / 8) := by
  obtain ⟨hg0, hg1, hR0, hR1, he0, -, -, -, hrb, h2pos, h2le, -, -⟩ := mc_params Δ lam hs
  obtain ⟨hSpos, -, -, -, -⟩ := center_scale Δ lam hs r hr
  have hkey := mc_key Δ lam hs r rs hr hstar
  have hl0 := hs.2.1
  set k := kP Δ lam
  set g := gQ Δ lam
  set η := etaQ Δ lam
  set R := RstarQ lam k rs with hRdef
  set M : ℚ := 1 + g / 8
  have hSq : (0 : ℚ) < scaleS k r := by exact_mod_cast hSpos
  have hKpos : (0 : ℚ) < 2 ^ k := by positivity
  have hR : 0 ≤ R := by
    simp only [R, RstarQ]
    exact mul_nonneg hl0.le (Finset.prod_nonneg fun i _ => by positivity)
  set T := c1Q η lam k r rs * ∑ i, xQ η k (rs i) with hTdef
  have hTeq : T = R * ((2 : ℚ) ^ k / scaleS k r) *
      ∑ i, (scaleS k (rs i) : ℚ) / ((2 : ℚ) ^ k + rs i) := by
    rw [hTdef]
    unfold c1Q etaDQ xQ
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (0 : ℚ) < 2 ^ k + rs i := by positivity
    field_simp
    exact mul_comm _ _
  have hT0 : 0 ≤ T := by
    rw [hTeq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)

  have hT2 : T ^ 2 ≤ rho2Q Δ lam * M ^ 2 := by
    have hreal : ((T : ℚ) : ℝ) ^ 2 ≤ ((rho2Q Δ lam : ℚ) : ℝ) * ((M : ℚ) : ℝ) ^ 2 := by
      set K : ℝ := 2 ^ k with hK
      have hK0 : (0 : ℝ) < K := by positivity
      set xv : Fin d → ℝ := fun i => (rs i : ℝ) / K
      have hxv : ∀ i, 0 ≤ xv i := fun i => by positivity
      have hcon := contraction_R Δ lam hs d hd xv hxv
      have hRG : ((R : ℚ) : ℝ) = Gmap (lam : ℝ) xv := by
        rw [hRdef]; unfold RstarQ Gmap
        push_cast
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [xv]
        have : (0 : ℝ) < K + rs i := by positivity
        field_simp
        rw [hK]; ring
      rw [← hRG] at hcon
      set Rr : ℝ := ((R : ℚ) : ℝ)
      have hRr : 0 ≤ Rr := by simp only [Rr]; exact_mod_cast hR
      set U : ℝ := ∑ i, Real.sqrt (xv i / (1 + xv i))
      set W : ℝ := ∑ i, (scaleS k (rs i) : ℝ) / (K + rs i)
      set Sr : ℝ := (scaleS k r : ℝ)
      have hSr : 0 < Sr := by simp only [Sr]; exact_mod_cast hSq
      have hTr : ((T : ℚ) : ℝ) = Rr * (K / Sr) * W := by
        rw [hTeq]; push_cast; rfl
      have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => by positivity
      have hWU : W ≤ 2 * U := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hKr : (0 : ℝ) < K + rs i := by positivity
        have hxe : xv i / (1 + xv i) = (rs i : ℝ) / (K + rs i) := by
          simp only [xv]; field_simp
        rw [hxe]
        have hsq : ((scaleS k (rs i) : ℝ)) ^ 2 ≤ 4 * (rs i : ℝ) * (K + rs i) := by
          have := (mc_scale_facts k (rs i)).2.2.1
          rw [hK]; exact_mod_cast this
        have : (scaleS k (rs i) : ℝ) / (K + rs i) / 2 ≤ Real.sqrt ((rs i : ℝ) / (K + rs i)) := by
          apply Real.le_sqrt_of_sq_le
          have e2 : ((scaleS k (rs i) : ℝ) / (K + rs i) / 2) ^ 2 =
              (scaleS k (rs i) : ℝ) ^ 2 / (4 * (K + rs i) ^ 2) := by
            field_simp; ring
          rw [e2, div_le_div_iff₀ (by positivity) hKr]
          nlinarith [mul_le_mul_of_nonneg_left hsq hKr.le]
        linarith
      have h1 : Rr ^ 2 * U ^ 2 ≤ Rr * (1 + Rr) * (rho2Q Δ lam : ℝ) := by
        have e : Rr ^ 2 * U ^ 2 = Rr * (1 + Rr) * (Rr / (1 + Rr) * U ^ 2) := by
          field_simp
        rw [e]; exact mul_le_mul_of_nonneg_left hcon (by positivity)
      have h2 : W ^ 2 ≤ 4 * U ^ 2 := by
        have := pow_le_pow_left₀ hW0 hWU 2; nlinarith
      have h3 : 4 * Rr * (1 + Rr) * (K / Sr) ^ 2 ≤ ((M : ℚ) : ℝ) ^ 2 := by
        have hk' : 4 * Rr * (1 + Rr) * K ^ 2 ≤ ((M : ℚ) : ℝ) ^ 2 * Sr ^ 2 := by
          have := hkey
          simp only [Rr, Sr, hK]
          exact_mod_cast this
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        exact hk'
      have h2pos' : (0 : ℝ) ≤ (rho2Q Δ lam : ℝ) := by exact_mod_cast h2pos.le
      rw [hTr]
      calc (Rr * (K / Sr) * W) ^ 2 = Rr ^ 2 * (K / Sr) ^ 2 * W ^ 2 := by ring
        _ ≤ Rr ^ 2 * (K / Sr) ^ 2 * (4 * U ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * (K / Sr) ^ 2 * (Rr ^ 2 * U ^ 2) := by ring
        _ ≤ 4 * (K / Sr) ^ 2 * (Rr * (1 + Rr) * (rho2Q Δ lam : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (rho2Q Δ lam : ℝ) * (4 * Rr * (1 + Rr) * (K / Sr) ^ 2) := by ring
        _ ≤ (rho2Q Δ lam : ℝ) * ((M : ℚ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h3 h2pos'
    exact_mod_cast hreal
  have hb : 0 ≤ rhobQ Δ lam * M := by
    rw [hrb]; have : 0 ≤ 1 - g := by linarith
    positivity
  have hT2' : T ^ 2 ≤ (rhobQ Δ lam * M) ^ 2 := by
    calc T ^ 2 ≤ rho2Q Δ lam * M ^ 2 := hT2
      _ ≤ rhobQ Δ lam ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right h2le (by positivity)
      _ = (rhobQ Δ lam * M) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hT0 hb two_ne_zero).1 hT2'

lemma mc_poly (g : ℚ) (hg0 : 0 < g) :
    (1 - g) * (1 + g / 8) * (1 + g / 16) ≤ 1 - g / 2 := by
  nlinarith [mul_pos hg0 hg0, mul_pos (mul_pos hg0 hg0) hg0]

theorem local_budget (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) (d : ℕ) (hd : d ≤ Δ - 1)
    (r : ℕ) (rs : Fin d → ℕ)
    (hr : (RloQ Δ lam / 2 : ℚ) ≤ (r : ℚ) / 2 ^ kP Δ lam ∧ (r : ℚ) / 2 ^ kP Δ lam ≤ lam)
    (hrs : ∀ i, (RloQ Δ lam / 2 : ℚ) ≤ (rs i : ℚ) / 2 ^ kP Δ lam ∧
      (rs i : ℚ) / 2 ^ kP Δ lam ≤ lam)
    (hstar : |RstarQ lam (kP Δ lam) rs - (r : ℚ) / 2 ^ kP Δ lam| ≤ deltaQ Δ lam) :
    0 ≤ PtQ (etaQ Δ lam) lam (kP Δ lam) r rs ∧
      |c0Q (etaQ Δ lam) lam (kP Δ lam) r rs| + PtQ (etaQ Δ lam) lam (kP Δ lam) r rs ≤ 1 ∧
      offspringQ (etaQ Δ lam) lam (kP Δ lam) r rs ≤ 1 - gQ Δ lam / 2 := by
  obtain ⟨hg0, hg1, hR0, hR1, he0, he1, he2, hδ, hrb, -, -, -, -⟩ := mc_params Δ lam hs
  obtain ⟨hSpos, -, -, -, -⟩ := center_scale Δ lam hs r hr
  have hT := mc_T_bound Δ lam hs d hd r rs hr hstar
  have hl0 := hs.2.1
  have hΔ := hs.1
  set k := kP Δ lam
  set g := gQ Δ lam
  set η := etaQ Δ lam
  set R := RstarQ lam k rs
  have hSq : (0 : ℚ) < scaleS k r := by exact_mod_cast hSpos
  have hKpos : (0 : ℚ) < 2 ^ k := by positivity
  have hR : 0 ≤ R := by
    simp only [R, RstarQ]
    exact mul_nonneg hl0.le (Finset.prod_nonneg fun i _ => by positivity)
  have hD0 : 0 < etaDQ η k r := by unfold etaDQ; positivity
  have hc1 : 0 ≤ c1Q η lam k r rs := div_nonneg hR hD0.le
  set x : Fin d → ℚ := fun i => xQ η k (rs i) with hxdef
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2 * η := by
    intro i
    have hS2 : (scaleS k (rs i) : ℚ) ≤ 2 * rs i + 2 ^ k := by
      exact_mod_cast (mc_scale_facts k (rs i)).2.1
    have hKr : (0 : ℚ) < 2 ^ k + rs i := by positivity
    refine ⟨by simp only [x, xQ]; positivity, ?_⟩
    simp only [x, xQ]
    rw [div_le_iff₀ hKr]
    have := mul_le_mul_of_nonneg_left hS2 he0.le
    nlinarith
  have hη : 2 * η < 1 := by nlinarith

  have hc0 : |c0Q η lam k r rs| ≤ g / 8 := by
    unfold c0Q
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have hD : η * RloQ Δ lam ≤ etaDQ η k r := by
      unfold etaDQ
      rw [le_div_iff₀ hKpos]
      have hS1 : (2 : ℚ) * r ≤ scaleS k r := by exact_mod_cast (mc_scale_facts k r).1
      have hrK : RloQ Δ lam / 2 * 2 ^ k ≤ r := by rw [← le_div_iff₀ hKpos]; exact hr.1
      have := mul_le_mul_of_nonneg_left hS1 he0.le
      nlinarith
    have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℚ) ≤ g / 8)
    rw [hδ] at hstar
    nlinarith

  have hxlt : ∀ i, 0 < 1 - x i := fun i => by linarith [(hx i).2]
  set P := ∏ i, (1 - x i)⁻¹ with hPdef
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => (inv_pos.2 (hxlt i)).le
  have hP1 : 1 ≤ P := by
    calc (1 : ℚ) = ∏ _i : Fin d, (1 : ℚ) := by simp
      _ ≤ P := Finset.prod_le_prod (fun _ _ => zero_le_one)
          (fun i _ => one_le_inv₀ (hxlt i) |>.2 (by linarith [(hx i).1]))
  have hq0 : 0 < 1 - 2 * η := by linarith
  have hPle : P ≤ ((1 - 2 * η)⁻¹) ^ d := by
    calc P ≤ ∏ _i : Fin d, (1 - 2 * η)⁻¹ :=
          Finset.prod_le_prod (fun i _ => (inv_pos.2 (hxlt i)).le)
            (fun i _ => inv_anti₀ hq0 (by linarith [(hx i).2]))
      _ = _ := by simp
  have hPprod : P * ∏ i, (1 - x i) = 1 := by
    rw [hPdef, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (hxlt i).ne'
  have hsum := (mc_one_sub_prod_le_sum Finset.univ x (fun i _ => (hx i).1)
    (fun i _ => by linarith [(hx i).2])).2.2
  have hsum2 : ∑ i, x i ≤ ∑ i, x i / (1 - x i) :=
    Finset.sum_le_sum fun i _ => le_div_self (hx i).1 (hxlt i) (by linarith [(hx i).1])
  have hsum3 : ∑ i, x i / (1 - x i) ≤ (∑ i, x i) / (1 - 2 * η) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_left (hx i).1 hq0 (by linarith [(hx i).2])
  have hsum0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx i).1

  have hB : ((1 - 2 * η)⁻¹) ^ Δ ≤ 1 + g / 16 := by
    have hbern := one_add_mul_le_pow (a := -(2 * η)) (by linarith) Δ
    have hΔq : (0 : ℚ) ≤ Δ := by positivity
    rw [inv_pow, ← one_div, div_le_iff₀ (by positivity)]
    have h1 : 1 - g / 32 ≤ (1 - 2 * η) ^ Δ := by
      have e1 : (1 : ℚ) + Δ * -(2 * η) = 1 - 2 * (η * Δ) := by ring
      have e2 : (1 + -(2 * η)) ^ Δ = (1 - 2 * η) ^ Δ := by ring
      rw [e1, e2] at hbern
      linarith
    have h2 : 0 ≤ 1 + g / 16 := by positivity
    nlinarith
  have hinv1 : 1 ≤ (1 - 2 * η)⁻¹ := one_le_inv₀ hq0 |>.2 (by linarith)
  have hoff : offspringQ η lam k r rs ≤
      (c1Q η lam k r rs * ∑ i, x i) * ((1 - 2 * η)⁻¹) ^ Δ := by
    unfold offspringQ
    calc c1Q η lam k r rs * P * ∑ i, x i / (1 - x i)
        ≤ c1Q η lam k r rs * ((1 - 2 * η)⁻¹) ^ d * ((∑ i, x i) / (1 - 2 * η)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hPle hc1) hsum3
            (Finset.sum_nonneg fun i _ => div_nonneg (hx i).1 (hxlt i).le) (by positivity)
      _ = (c1Q η lam k r rs * ∑ i, x i) * ((1 - 2 * η)⁻¹) ^ (d + 1) := by
          rw [pow_succ, div_eq_mul_inv]; ring
      _ ≤ (c1Q η lam k r rs * ∑ i, x i) * ((1 - 2 * η)⁻¹) ^ Δ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv1 (by omega))
            (mul_nonneg hc1 hsum0)
  have hoffle : offspringQ η lam k r rs ≤ 1 - g / 2 := by
    rw [hrb] at hT
    have hTn : 0 ≤ c1Q η lam k r rs * ∑ i, x i := mul_nonneg hc1 hsum0
    have h1 := mul_le_mul hT hB (by positivity) (by nlinarith)
    have h2 := mc_poly g hg0
    linarith
  have hPt0 : 0 ≤ PtQ η lam k r rs := by
    unfold PtQ; exact mul_nonneg hc1 (by linarith)
  have hPtle : PtQ η lam k r rs ≤ offspringQ η lam k r rs := by
    unfold PtQ offspringQ
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc1
    have : P - 1 = P * (1 - ∏ i, (1 - x i)) := by rw [mul_sub, hPprod]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hsum.trans hsum2) hP0
  exact ⟨hPt0, by linarith, hoffle⟩

end HCLS

end


