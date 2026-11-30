-- Prove2me | solution 1 for RGGThreshold.rb_52a
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:24:35.485131+00:00
-- url     : https://prove2.me/submissions/9addfd04-896c-479e-a50d-77c7e06e71c3

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Theorems.hex_99.hex_9c.Thm_RGGThreshold_rbf52_geo
import Theorems.hex_3a.hex_b7.Thm_RGGThreshold_rbf52_zp
import Theorems.hex_e0.hex_7d.Thm_RGGThreshold_rbf52_lam_lip
import Theorems.hex_ac.hex_fc.Thm_RGGThreshold_rbf52_edge
import Theorems.hex_65.hex_b0.Thm_RGGThreshold_rbf52_num
import Theorems.hex_b3.hex_8f.Thm_RGGThreshold_rbf_cpkle

open MeasureTheory Set Filter RGGThreshold

namespace RBF52a

lemma meas_firstCoord (k : ℕ) : Measurable (firstCoord : RGGDetect.Sph k → ℝ) := by
  unfold firstCoord
  by_cases h : 0 < k
  · simp only [dif_pos h]
    exact ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _ |>.comp continuous_subtype_val)).measurable
  · simp only [dif_neg h]; exact measurable_const

lemma ip_symm {n : ℕ} (s : ℕ) (W : Fin n → Fin n → ℝ) (i j : Fin n) :
    ipUpTo s W i j = ipUpTo s W j i := by
  unfold ipUpTo
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- `ρ` with `ρ² r_i² r_v² = 1-u` and `r²` within `ε` of `1-u`: `|ρ - 1 - u/2| ≤ 4u² + 12ε`. -/
lemma rho_est (u ε ri rv ρ : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 100) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (hri : |ri ^ 2 - (1 - u)| ≤ ε) (hrv : |rv ^ 2 - (1 - u)| ≤ ε)
    (hρ0 : 0 < ρ) (hρ : ρ ^ 2 * (ri ^ 2 * rv ^ 2) = 1 - u) :
    |ρ - 1 - u / 2| ≤ 4 * u ^ 2 + 12 * ε := by
  set α := ri ^ 2 - (1 - u) with hα
  set β := rv ^ 2 - (1 - u) with hβ
  set q := ri ^ 2 * rv ^ 2 with hq
  set e := q - (1 - u) ^ 2 with he
  have he' : e = (1 - u) * (α + β) + α * β := by rw [he, hq, hα, hβ]; ring
  have hαβ : |α * β| ≤ ε * ε := by
    rw [abs_mul]; exact mul_le_mul hri hrv (abs_nonneg _) hε
  have h1u : |(1 - u) * (α + β)| ≤ 1 * (ε + ε) := by
    rw [abs_mul]
    apply mul_le_mul _ ((abs_add_le _ _).trans (add_le_add hri hrv)) (abs_nonneg _) zero_le_one
    rw [abs_of_nonneg (by linarith)]; linarith
  have hεε : ε * ε ≤ ε / 100 := by
    have := mul_le_mul_of_nonneg_left hε1 hε; linarith
  have heb : |e| ≤ 3 * ε := by
    rw [he']
    have := abs_add_le ((1 - u) * (α + β)) (α * β)
    linarith
  have hw2 : 98 / 100 ≤ (1 - u) ^ 2 := by nlinarith
  have hqlo : 93 / 100 ≤ q := by
    have := (abs_le.1 heb).1; linarith
  set N := (1 - u) - q * (1 + u / 2) ^ 2 with hN
  have key : (ρ - 1 - u / 2) * ((ρ + 1 + u / 2) * q) = N := by
    have : (ρ - 1 - u / 2) * ((ρ + 1 + u / 2) * q) = ρ ^ 2 * q - (1 + u / 2) ^ 2 * q := by ring
    rw [this, hρ, hN]; ring
  have hN' : N = (3 / 4 * u ^ 2 - u ^ 3 / 2 - u ^ 4 / 4) - e * (1 + u / 2) ^ 2 := by
    rw [hN, he]; ring
  have hpoly0 : 0 ≤ 3 / 4 * u ^ 2 - u ^ 3 / 2 - u ^ 4 / 4 := by
    have h3 : u ^ 3 ≤ u ^ 2 / 100 := by
      have := mul_le_mul_of_nonneg_left hu1 (sq_nonneg u)
      linarith [show u ^ 2 * u = u ^ 3 by ring]
    have h4 : u ^ 4 ≤ u ^ 2 / 100 := by
      have h0 : 0 ≤ u ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_left hu1 h0
      have : u ^ 4 ≤ u ^ 3 / 100 := by linarith [show u ^ 3 * u = u ^ 4 by ring]
      have : u ^ 3 / 100 ≤ u ^ 2 / 100 := by linarith
      linarith
    have := sq_nonneg u
    linarith
  have hpoly1 : 3 / 4 * u ^ 2 - u ^ 3 / 2 - u ^ 4 / 4 ≤ 3 / 4 * u ^ 2 := by
    have : 0 ≤ u ^ 3 := by positivity
    have : 0 ≤ u ^ 4 := by positivity
    linarith
  have hc2 : (1 + u / 2) ^ 2 ≤ 11 / 10 := by nlinarith
  have hc20 : 0 ≤ (1 + u / 2) ^ 2 := sq_nonneg _
  have hNe : |e * (1 + u / 2) ^ 2| ≤ 3 * ε * (11 / 10) := by
    rw [abs_mul, abs_of_nonneg hc20]; exact mul_le_mul heb hc2 hc20 (by linarith)
  have hNb : |N| ≤ 3 / 4 * u ^ 2 + 4 * ε := by
    rw [hN']
    have := abs_sub (3 / 4 * u ^ 2 - u ^ 3 / 2 - u ^ 4 / 4) (e * (1 + u / 2) ^ 2)
    rw [abs_of_nonneg hpoly0] at this
    linarith
  have hP : 93 / 100 ≤ (ρ + 1 + u / 2) * q := by
    have : 1 ≤ ρ + 1 + u / 2 := by linarith
    have := mul_le_mul this hqlo (by norm_num) (by linarith)
    linarith
  have habs : |ρ - 1 - u / 2| * ((ρ + 1 + u / 2) * q) = |N| := by
    rw [← key, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (ρ + 1 + u / 2) * q)]
  have h93 : |ρ - 1 - u / 2| * (93 / 100) ≤ |N| := by
    rw [← habs]; exact mul_le_mul_of_nonneg_left hP (abs_nonneg _)
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  linarith

lemma big_d (n : ℕ) (hn : (10 : ℝ) ^ 20 ≤ n) (d : ℝ) (hd : (n : ℝ) ^ (12 / 5 : ℝ) ≤ d) :
    10 ^ 8 * (n : ℝ) ^ 2 ≤ d := by
  have hx : (0 : ℝ) < n := by linarith [show (0 : ℝ) < 10 ^ 20 by norm_num]
  have h1 : (n : ℝ) ^ (12 / 5 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 / 5 : ℝ) := by
    rw [show (12 / 5 : ℝ) = ((2 : ℕ) : ℝ) + 2 / 5 by norm_num, Real.rpow_add hx, Real.rpow_natCast]
  have h2 : (10 : ℝ) ^ 8 ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
    by_contra h
    push Not at h
    have hy0 : 0 ≤ (n : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_nonneg hx.le _
    have h3 : ((n : ℝ) ^ (2 / 5 : ℝ)) ^ 5 < ((10 : ℝ) ^ 8) ^ 5 := by gcongr
    have h4 : ((n : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    rw [h4] at h3
    have : (10 : ℝ) ^ 40 ≤ (n : ℝ) ^ 2 := by nlinarith
    norm_num at h3; linarith
  rw [h1] at hd
  have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  nlinarith

lemma log_cube (x : ℝ) (hx : 0 < x) : Real.log x ^ 3 ≤ 27 * x := by
  set y := x ^ ((3 : ℕ) : ℝ)⁻¹ with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx _
  have hly : Real.log y = ((3 : ℕ) : ℝ)⁻¹ * Real.log x := Real.log_rpow hx _
  have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
  have h2 : y ^ 3 = x := Real.rpow_inv_natCast_pow hx.le (by norm_num)
  rcases le_or_gt 0 (Real.log x) with h | h
  · have h3 : Real.log x ≤ 3 * y := by
      have : Real.log x = 3 * Real.log y := by rw [hly]; push_cast; ring
      linarith
    calc Real.log x ^ 3 ≤ (3 * y) ^ 3 := by gcongr
      _ = 27 * y ^ 3 := by ring
      _ = 27 * x := by rw [h2]
  · have : Real.log x ^ 3 < 0 := by
      have : Real.log x ^ 3 = -((-Real.log x) ^ 3) := by ring
      rw [this]; have : 0 < (-Real.log x) ^ 3 := pow_pos (by linarith) 3
      linarith
    linarith

lemma rpow_half_nat (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (r : ℝ) (hr : r = (1 / 2) * (k : ℝ)) :
    x ^ r = Real.sqrt x ^ k := by
  rw [hr, Real.rpow_mul hx, Real.rpow_natCast, ← Real.sqrt_eq_rpow]


set_option maxHeartbeats 800000 in
lemma per_i {n : ℕ} (d : ℕ) (p τ C₄ ℓ ε Δ : ℝ) (H : SimpleGraph (Fin n)) (v i : Fin n)
    (t : Fin n → Fin n → ℝ) (hvi : v < i)
    (hedge : ∀ k : ℕ, 3 ≤ k → ∀ θ tt : ℝ,
      (sphMarg k).real (Set.Ici θ) ≤ gaussCDF (-tt) *
        Real.exp (C₄ * ((1 + (Real.sqrt k * θ) ^ 4) / k) +
          millsLam (-tt) * (tt - Real.sqrt k * θ)) ∧
      (0 ≤ θ → (sphMarg k).real (Set.Iio θ) ≤ gaussCDF tt *
        Real.exp (C₄ * ((1 + (Real.sqrt k * θ) ^ 4) / k) +
          -millsLam tt * (tt - Real.sqrt k * θ))))
    (hC₄ : 0 ≤ C₄) (hd6 : 6 ≤ d) (hvd : 2 * v.val ≤ d) (hℓ : 1 ≤ ℓ)
    (hu1 : (v.val : ℝ) / d ≤ 1 / 100) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (hγ1 : Real.sqrt d * ε ≤ 1 / 100)
    (hzp : 1 / 4 ≤ zp p) (hzp2 : zp p ≤ 2 * ℓ)
    (hΔ : |Real.sqrt d * τ - zp p| ≤ Δ) (hΔ1 : Δ ≤ 1 / 100)
    (hpi : |ipUpTo v.val (tW t) i i - (v.val : ℝ) / d| ≤ ε)
    (hpv : |ipUpTo v.val (tW t) v v - (v.val : ℝ) / d| ≤ ε)
    (hA : |ipUpTo v.val (tW t) v i| ≤ ε)
    (hla : millsLam (-zp p) = aCoef p / p) (hln : millsLam (zp p) = aCoef p / (1 - p)) :
    ∃ Λ e : ℝ, (sphMarg (d - v.val)).real (agreeI τ H v t i) ≤
        PhiS p d H v.val (tW t) v i * Real.exp e ∧
      e ≤ 2 * C₄ * 4097 * ℓ ^ 4 / d - (v.val / d : ℝ) / 2 * zp p * Λ +
        ((v.val / d : ℝ) / 2 * (Real.sqrt d * ε) + (4 * (v.val / d : ℝ) ^ 2 + 12 * ε) * (4 * ℓ) +
          2 * Δ) * |Λ| ∧
      |Λ - lam p H v i| ≤ Real.sqrt d * ε := by
  set u : ℝ := (v.val : ℝ) / d with hu
  have hAsym : ipUpTo v.val (tW t) v i = ipUpTo v.val (tW t) i v := ip_symm _ _ _ _
  set A := ipUpTo v.val (tW t) i v with hAdef
  rw [hAsym] at hA
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set D := Real.sqrt d with hD
  have hD0 : 0 < D := Real.sqrt_pos.2 hd0
  have hDsq : D ^ 2 = d := Real.sq_sqrt hd0.le
  set γ := D * ε with hγ
  set g := D * A with hg
  have hgabs : |g| ≤ γ := by
    rw [hg, abs_mul, abs_of_pos hD0]; exact mul_le_mul_of_nonneg_left hA hD0.le
  set z := zp p with hz
  set cd := D * τ with hcd
  set tt := z - g with htt
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hii : ipUpTo v.val (tW t) i i < 1 := by have := (abs_le.1 hpi).2; linarith
  have hvv : ipUpTo v.val (tW t) v v < 1 := by have := (abs_le.1 hpv).2; linarith
  have hvi' : v.val ≤ i.val := le_of_lt (Fin.lt_iff_val_lt_val.1 hvi)
  obtain ⟨hri0, hri2⟩ := RGGThreshold.rbf52_geo t i v.val hvi' hii
  obtain ⟨hrv0, hrv2⟩ := RGGThreshold.rbf52_geo t v v.val le_rfl hvv
  set ri := rres t i v.val with hri
  set rv := rres t v v.val with hrv
  set m := ri * rv with hm
  have hm0 : 0 < m := mul_pos hri0 hrv0
  have hri' : |ri ^ 2 - (1 - u)| ≤ ε := by
    rw [hri2, show 1 - ipUpTo v.val (tW t) i i - (1 - u) = -(ipUpTo v.val (tW t) i i - u) by ring,
      abs_neg]
    exact hpi
  have hrv' : |rv ^ 2 - (1 - u)| ≤ ε := by
    rw [hrv2, show 1 - ipUpTo v.val (tW t) v v - (1 - u) = -(ipUpTo v.val (tW t) v v - u) by ring,
      abs_neg]
    exact hpv
  set k := d - v.val with hk
  have hk3 : 3 ≤ k := by omega
  have hkR : (k : ℝ) = d - v.val := by rw [hk, Nat.cast_sub (by omega)]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkd : (d : ℝ) ≤ 2 * k := by
    rw [hkR]; have : (2 * v.val : ℝ) ≤ d := by exact_mod_cast hvd
    linarith
  have hsk0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  set ρ := Real.sqrt k / (D * m) with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hsk0 (mul_pos hD0 hm0)
  have hρ2 : ρ ^ 2 * (ri ^ 2 * rv ^ 2) = 1 - u := by
    have hri_ne : ri ≠ 0 := hri0.ne'
    have hrv_ne : rv ≠ 0 := hrv0.ne'
    have hd_ne : (d : ℝ) ≠ 0 := hd0.ne'
    rw [hρ, div_pow, mul_pow, Real.sq_sqrt hk0.le, hDsq, hkR, hu, hm]
    field_simp <;> ring
  have hδ := rho_est u ε ri rv ρ hu0 hu1 hε0 hε1 hri' hrv' hρ0 hρ2
  set θ := (τ - A) / m with hθ
  set c := Real.sqrt k * θ with hc
  have hc_eq : c = ρ * (cd - g) := by
    have hD_ne : D ≠ 0 := hD0.ne'
    have hm_ne : m ≠ 0 := hm0.ne'
    rw [hc, hθ, hρ, hcd, hg]; field_simp <;> ring
  have hu2 : u ^ 2 ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hu1 hu0; linarith [show u * u = u ^ 2 by ring]
  have hρ_le : ρ ≤ 2 := by have := (abs_le.1 hδ).2; linarith
  obtain ⟨hΔa, hΔb⟩ := abs_le.1 hΔ
  obtain ⟨hga, hgb⟩ := abs_le.1 hgabs
  have hcdg : 0 ≤ cd - g := by linarith
  have hθ0 : 0 ≤ θ := by
    have hD_ne : D ≠ 0 := hD0.ne'
    have : τ - A = (cd - g) / D := by rw [hcd, hg]; field_simp <;> ring
    rw [hθ, this]; exact div_nonneg (div_nonneg hcdg hD0.le) hm0.le
  have hcg3 : cd - g ≤ 3 * ℓ := by linarith
  have hcabs : |c| ≤ 8 * ℓ := by
    rw [hc_eq, abs_mul, abs_of_pos hρ0, abs_of_nonneg hcdg]
    have := mul_le_mul hρ_le hcg3 hcdg (by norm_num)
    linarith
  have hc4 : 1 + c ^ 4 ≤ 4097 * ℓ ^ 4 := by
    have h0 : c ^ 2 ≤ (8 * ℓ) ^ 2 := by rw [← sq_abs]; gcongr
    have h1 : c ^ 4 ≤ (8 * ℓ) ^ 4 := by
      have h3 : (c ^ 2) ^ 2 ≤ ((8 * ℓ) ^ 2) ^ 2 := by gcongr
      rw [← pow_mul, ← pow_mul] at h3; exact h3
    have h2 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ
    linarith [show (8 * ℓ) ^ 4 = 4096 * ℓ ^ 4 by ring]
  have hfirst : C₄ * ((1 + c ^ 4) / k) ≤ 2 * C₄ * 4097 * ℓ ^ 4 / d := by
    have hpos : 0 ≤ 1 + c ^ 4 := by positivity
    have h1 : (1 + c ^ 4) / k ≤ 2 * (1 + c ^ 4) / d := by
      rw [div_le_div_iff₀ hk0 hd0]
      have := mul_le_mul_of_nonneg_left hkd hpos; linarith
    have h2 : 2 * (1 + c ^ 4) / d ≤ 2 * (4097 * ℓ ^ 4) / d := by gcongr
    calc C₄ * ((1 + c ^ 4) / k) ≤ C₄ * (2 * (4097 * ℓ ^ 4) / d) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hC₄
      _ = _ := by ring
  have htt_abs : |tt| ≤ 4 * ℓ := by rw [abs_le]; constructor <;> linarith
  -- error algebra
  have herr : ∀ Λ : ℝ, Λ * (tt - c) ≤ -(u / 2 * z * Λ) +
      (u / 2 * γ + (4 * u ^ 2 + 12 * ε) * (4 * ℓ) + 2 * Δ) * |Λ| := by
    intro Λ
    set δ := ρ - 1 - u / 2 with hδdef
    have ident : Λ * (tt - c) = -(u / 2 * z * Λ) + u / 2 * (g * Λ) - δ * tt * Λ -
        ρ * (cd - z) * Λ := by
      rw [hc_eq, htt, hδdef]; ring
    have e1 : u / 2 * (g * Λ) ≤ u / 2 * γ * |Λ| := by
      have : g * Λ ≤ γ * |Λ| := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgabs (abs_nonneg _))
      calc u / 2 * (g * Λ) ≤ u / 2 * (γ * |Λ|) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have e2 : -(δ * tt * Λ) ≤ (4 * u ^ 2 + 12 * ε) * (4 * ℓ) * |Λ| := by
      have h1 : -(δ * tt * Λ) ≤ |δ| * |tt| * |Λ| := by
        rw [← abs_mul, ← abs_mul]; exact neg_le_abs _
      have h2 : |δ| * |tt| ≤ (4 * u ^ 2 + 12 * ε) * (4 * ℓ) :=
        mul_le_mul hδ htt_abs (abs_nonneg _) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    have e3 : -(ρ * (cd - z) * Λ) ≤ 2 * Δ * |Λ| := by
      have h1 : -(ρ * (cd - z) * Λ) ≤ |ρ| * |cd - z| * |Λ| := by
        rw [← abs_mul, ← abs_mul]; exact neg_le_abs _
      have h2 : |ρ| * |cd - z| ≤ 2 * Δ := by
        rw [abs_of_pos hρ0]
        exact mul_le_mul hρ_le hΔ (abs_nonneg _) (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    rw [ident]; linarith
  have hmx : ∀ x : ℝ, x * ri * rv = x * m := fun x => by rw [hm]; ring
  by_cases hadj : H.Adj v i
  · refine ⟨millsLam (-tt), C₄ * ((1 + c ^ 4) / k) + millsLam (-tt) * (tt - c), ?_, ?_, ?_⟩
    · have hset : agreeI τ H v t i = Ici θ := by
        ext x
        show (τ ≤ A + x * ri * rv ↔ H.Adj v i) ↔ θ ≤ x
        simp only [hadj, iff_true]
        rw [hmx, hθ, div_le_iff₀ hm0]
        constructor <;> intro h <;> linarith
      have hPhi : PhiS p d H v.val (tW t) v i = gaussCDF (-tt) := by
        unfold PhiS; rw [if_pos hadj, hAsym, ← hD, ← hz, htt, hg]
        congr 1; ring
      rw [hset, hPhi]; exact (hedge k hk3 θ tt).1
    · have := herr (millsLam (-tt)); linarith
    · have hl : lam p H v i = millsLam (-z) := by
        unfold lam; rw [if_neg (ne_of_lt hvi), if_pos hadj, hla]
      rw [hl]
      have := RGGThreshold.rbf52_lam_lip (-tt) (-z)
      rw [show -tt - -z = g by rw [htt]; ring] at this
      exact this.trans hgabs
  · refine ⟨-millsLam tt, C₄ * ((1 + c ^ 4) / k) + -millsLam tt * (tt - c), ?_, ?_, ?_⟩
    · have hset : agreeI τ H v t i = Iio θ := by
        ext x
        show (τ ≤ A + x * ri * rv ↔ H.Adj v i) ↔ x < θ
        simp only [hadj, iff_false, not_le]
        rw [hmx, hθ, lt_div_iff₀ hm0]
        constructor <;> intro h <;> linarith
      have hPhi : PhiS p d H v.val (tW t) v i = gaussCDF tt := by
        unfold PhiS; rw [if_neg hadj, hAsym, ← hD, ← hz, htt, hg]
      rw [hset, hPhi]; exact (hedge k hk3 θ tt).2 hθ0
    · have := herr (-millsLam tt); linarith
    · have hl : lam p H v i = -millsLam z := by
        unfold lam; rw [if_neg (ne_of_lt hvi), if_neg hadj, hln]
      rw [hl, show -millsLam tt - -millsLam z = millsLam z - millsLam tt by ring]
      have := RGGThreshold.rbf52_lam_lip z tt
      rw [show z - tt = g by rw [htt]; ring] at this
      exact this.trans hgabs

set_option maxHeartbeats 1000000 in
lemma tail_bound (n d : ℕ) (p ℓ K C₄ Cc u ε γ Δ Labs Lsum z E A1 A2 c : ℝ)
    (hn0 : (0 : ℝ) < n) (hn1 : (1 : ℝ) ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hnp : 1 ≤ n * p) (hd0 : (0 : ℝ) < d)
    (hD4 : 10 ^ 4 * (n : ℝ) ≤ Real.sqrt d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ 2 * Real.log n)
    (hsl : Real.sqrt (Real.log n) ≤ ℓ) (hK : 0 < K) (hC₄ : 0 ≤ C₄) (hCcm : 0 ≤ Cc)
    (hu0 : 0 ≤ u) (hun : u ≤ n / d)
    (hεdef : ε = 10 * Real.sqrt (n * Real.log n) / d) (hε0 : 0 ≤ ε)
    (hγ : γ = Real.sqrt d * ε) (hΔ0 : 0 ≤ Δ) (hΔdef : Δ = Cc * ℓ ^ 3 / d)
    (hLa : Labs ≤ 9 / 2 * ℓ * (K * p * n)) (hL0 : 0 ≤ Labs)
    (hLs : |Lsum| ≤ 9 / 2 * ℓ * (K * Real.sqrt (p * n * Real.log n)))
    (hz1 : 1 / 4 ≤ z) (hz3 : z ≤ 2 * ℓ) (hcard : c ≤ n)
    (hΛsum : Lsum - c * γ ≤ A1) (hΛabs : A2 ≤ Labs + c * γ)
    (hsum1 : E ≤ c * (2 * C₄ * 4097 * ℓ ^ 4 / d) - u / 2 * z * A1 +
      (u / 2 * γ + (4 * u ^ 2 + 12 * ε) * (4 * ℓ) + 2 * Δ) * A2)
    (hsnl : Real.sqrt (n * Real.log n) ≤ n) :
    E ≤ 16 * (10000 * (1 + C₄ + K + Cc + Cc * K)) * Real.log n ^ 4 * RGGThreshold.Rerr n d p := by
  set Ctot := 10000 * (1 + C₄ + K + Cc + Cc * K) with hCtotdef
  have hCtot : 0 < Ctot := by
    have := mul_nonneg hCcm hK.le; rw [hCtotdef]; linarith
  set D := Real.sqrt d with hDdef
  have hD0 : 0 < D := Real.sqrt_pos.2 hd0
  have hDsq : D ^ 2 = d := Real.sq_sqrt hd0.le
  have hγ0 : 0 ≤ γ := by rw [hγ]; exact mul_nonneg hD0.le hε0
  have hDε : γ = 10 * Real.sqrt (n * Real.log n) / D := by
    have hD_ne : D ≠ 0 := hD0.ne'
    rw [hγ, hεdef, ← hDsq]; field_simp
  set s := Real.sqrt n with hsdef
  set q := Real.sqrt p with hqdef
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hq2 : q ^ 2 = p := Real.sq_sqrt hp0.le
  have hs1 : 1 ≤ s := by rw [hsdef, Real.le_sqrt' one_pos]; linarith
  have hq0 : 0 < q := Real.sqrt_pos.2 hp0
  have hq1 : q ≤ 1 := by
    have := Real.sqrt_le_sqrt hp1; rwa [Real.sqrt_one] at this
  have hsq : 1 ≤ s * q := by
    rw [hsdef, hqdef, ← Real.sqrt_mul hn0.le, Real.le_sqrt' one_pos]; linarith
  have hsD : s ^ 2 ≤ D := by rw [hs2]; linarith [show (n : ℝ) ≤ 10 ^ 4 * n by linarith]
  have hu_le : u ≤ s ^ 2 / D ^ 2 := by
    rw [hs2, hDsq]; exact hun
  have hsqrt_nl : Real.sqrt (n * Real.log n) ≤ ℓ * s := by
    rw [Real.sqrt_mul hn0.le, ← hsdef, mul_comm]
    exact mul_le_mul_of_nonneg_right hsl (Real.sqrt_nonneg _)
  have hε_le : ε ≤ 10 * ℓ * s / D ^ 2 := by
    rw [hDsq, hεdef]; apply div_le_div_of_nonneg_right _ hd0.le; linarith
  have hγ_le : γ ≤ 10 * ℓ * s / D := by
    rw [hDε]; apply div_le_div_of_nonneg_right _ hD0.le; linarith
  have hΔ_le : Δ ≤ 8 * Cc * ℓ ^ 3 / D ^ 2 := by
    rw [hDsq, hΔdef]; apply div_le_div_of_nonneg_right _ hd0.le
    have hℓ3 : 0 ≤ ℓ ^ 3 := pow_nonneg (by linarith) 3
    have := mul_nonneg hCcm hℓ3; linarith
  have hL_le : Labs ≤ 6 * ℓ * K * q ^ 2 * s ^ 2 := by
    rw [hq2, hs2]
    have : 0 ≤ ℓ * (K * p * n) := mul_nonneg (by linarith) (mul_pos (mul_pos hK hp0) hn0).le
    linarith
  have hLs_le : |Lsum| ≤ 6 * ℓ * K * s * q * ℓ := by
    have e1 : Real.sqrt (p * n * Real.log n) = q * s * Real.sqrt (Real.log n) := by
      rw [hqdef, hsdef, Real.sqrt_mul (mul_pos hp0 hn0).le, Real.sqrt_mul hp0.le]
    have h1 : Real.sqrt (p * n * Real.log n) ≤ q * s * ℓ := by
      rw [e1]; exact mul_le_mul_of_nonneg_left hsl (mul_nonneg hq0.le (by linarith))
    calc |Lsum| ≤ 9 / 2 * ℓ * (K * Real.sqrt (p * n * Real.log n)) := hLs
      _ ≤ 9 / 2 * ℓ * (K * (q * s * ℓ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hK.le) (by linarith)
      _ ≤ 6 * ℓ * K * s * q * ℓ := by
        have : 0 ≤ ℓ * K * (q * s * ℓ) := mul_nonneg (mul_nonneg (by linarith) hK.le)
          (mul_nonneg (mul_nonneg hq0.le (by linarith)) (by linarith))
        linarith
  have hz0 : 0 ≤ z := by linarith
  have hz_le : z ≤ 3 * ℓ := by linarith
  have hnum := RGGThreshold.rbf52_num s q D ℓ K C₄ Cc u ε γ Δ Labs Lsum z hs1 hq0 hq1 hsq hsD
    hℓ1 hK.le hC₄ hCcm hu0 hu_le hε0 hε_le hγ0 hγ_le hΔ0 hΔ_le hL0 hL_le hLs_le hz0 hz_le
  -- the error sum
  have hsum2 : E ≤ s ^ 2 * (2 * C₄ * 4097 * ℓ ^ 4 / D ^ 2) + u / 2 * z * |Lsum| +
      ((4 * u ^ 2 + 12 * ε) * (4 * ℓ) * (Labs + s ^ 2 * γ) +
        u / 2 * (4 * ℓ * γ * s ^ 2 + γ * Labs)) + 2 * Δ * (Labs + s ^ 2 * γ) := by
    have hc0 : 0 ≤ 2 * C₄ * 4097 * ℓ ^ 4 / d :=
      div_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) 4)) hd0.le
    have h1 : c * (2 * C₄ * 4097 * ℓ ^ 4 / d) ≤ n * (2 * C₄ * 4097 * ℓ ^ 4 / D ^ 2) := by
      rw [hDsq]; exact mul_le_mul_of_nonneg_right hcard hc0
    have huz : 0 ≤ u / 2 * z := mul_nonneg (by linarith) hz0
    have h2 : -(u / 2 * z * A1) ≤ u / 2 * z * |Lsum| + u / 2 * z * (n * γ) := by
      have : -A1 ≤ |Lsum| + n * γ := by
        have := neg_abs_le Lsum
        have := mul_le_mul_of_nonneg_right hcard hγ0
        linarith
      have := mul_le_mul_of_nonneg_left this huz
      linarith
    have hκ0 : 0 ≤ u / 2 * γ + (4 * u ^ 2 + 12 * ε) * (4 * ℓ) + 2 * Δ := by
      have h1 : 0 ≤ u / 2 * γ := mul_nonneg (by linarith) hγ0
      have h2 : 0 ≤ 4 * u ^ 2 + 12 * ε := by have := sq_nonneg u; linarith
      have h3 : 0 ≤ (4 * u ^ 2 + 12 * ε) * (4 * ℓ) := mul_nonneg h2 (by linarith)
      linarith
    have h3 : (u / 2 * γ + (4 * u ^ 2 + 12 * ε) * (4 * ℓ) + 2 * Δ) * A2 ≤
        (u / 2 * γ + (4 * u ^ 2 + 12 * ε) * (4 * ℓ) + 2 * Δ) * (Labs + n * γ) := by
      apply mul_le_mul_of_nonneg_left _ hκ0
      have := mul_le_mul_of_nonneg_right hcard hγ0
      linarith
    have h4 : u / 2 * z * (n * γ) + u / 2 * γ * (n * γ) ≤ u / 2 * (4 * ℓ * γ * n) := by
      have hzg : z + γ ≤ 4 * ℓ := by
        have : γ ≤ 1 / 100 := by
          rw [hDε, div_le_iff₀ hD0]; linarith
        linarith
      have h0 : 0 ≤ u / 2 * (n * γ) := mul_nonneg (by linarith) (mul_nonneg hn0.le hγ0)
      have := mul_le_mul_of_nonneg_left hzg h0
      linarith
    rw [hs2]
    linarith
  have hX : s ^ 2 * s * q / D ^ 2 + (s ^ 2) ^ 2 * s / (D ^ 2 * D) ≤ RGGThreshold.Rerr n d p := by
    unfold RGGThreshold.Rerr
    have e1 : (n : ℝ) ^ (3 / 2 : ℝ) = s ^ 3 := rpow_half_nat _ hn0.le 3 _ (by norm_num)
    have e2 : p ^ (1 / 2 : ℝ) = q := (Real.sqrt_eq_rpow p).symm
    have e3 : (n : ℝ) ^ (5 / 2 : ℝ) = s ^ 5 := rpow_half_nat _ hn0.le 5 _ (by norm_num)
    have e4 : (d : ℝ) ^ (3 / 2 : ℝ) = D ^ 3 := rpow_half_nat _ hd0.le 3 _ (by norm_num)
    rw [e1, e2, e3, e4, ← hDsq]
    have h1 : 0 ≤ (n : ℝ) ^ 4 * p ^ 2 / (D ^ 2) ^ 2 := by positivity
    have h2 : s ^ 2 * s * q / D ^ 2 = s ^ 3 * q / D ^ 2 := by ring
    have h3 : (s ^ 2) ^ 2 * s / (D ^ 2 * D) ≤ ((n : ℝ) ^ 3 * p ^ 2 + s ^ 5) / D ^ 3 := by
      rw [show (s ^ 2) ^ 2 * s / (D ^ 2 * D) = s ^ 5 / D ^ 3 by ring]
      apply div_le_div_of_nonneg_right _ (pow_nonneg hD0.le 3)
      have : 0 ≤ (n : ℝ) ^ 3 * p ^ 2 := by positivity
      linarith
    linarith
  have hs0 : 0 ≤ s := by linarith
  have hX0 : 0 ≤ s ^ 2 * s * q / D ^ 2 + (s ^ 2) ^ 2 * s / (D ^ 2 * D) :=
    add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs0 2) hs0) hq0.le) (pow_nonneg hD0.le 2))
      (div_nonneg (mul_nonneg (pow_nonneg (pow_nonneg hs0 2) 2) hs0) (mul_nonneg (pow_nonneg hD0.le 2) hD0.le))
  have hℓ4 : ℓ ^ 4 ≤ 16 * Real.log n ^ 4 := by
    have := pow_le_pow_left₀ (by linarith) hℓ2 4
    linarith [show (2 * Real.log n) ^ 4 = 16 * Real.log n ^ 4 by ring]
  calc E ≤ _ := hsum2
      _ ≤ Ctot * ℓ ^ 4 * (s ^ 2 * s * q / D ^ 2 + (s ^ 2) ^ 2 * s / (D ^ 2 * D)) := hnum
      _ ≤ Ctot * (16 * Real.log n ^ 4) * RGGThreshold.Rerr n d p :=
          mul_le_mul (mul_le_mul_of_nonneg_left hℓ4 hCtot.le) hX hX0 (mul_nonneg hCtot.le (by positivity))
      _ = _ := by ring

end RBF52a

set_option maxHeartbeats 1000000 in
open RBF52a in
theorem solution : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (RGGThreshold.sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), RGGThreshold.InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ,
    RGGThreshold.projWn d v.val (RGGThreshold.tW t) →
    ∏ i : Fin n, (if v < i then (RGGThreshold.sphMarg (d - v.val)).real
        (RGGThreshold.agreeI τ H v t i) else 1) ≤
      (∏ i : Fin n, if v < i then RGGThreshold.PhiS p d H v.val (RGGThreshold.tW t) v i else 1) *
        Real.exp (C * Real.log n ^ B * RGGThreshold.Rerr n d p) := by
  intro K hK
  obtain ⟨C₄, hC₄, hedge⟩ := RGGThreshold.rbf52_edge
  obtain ⟨Cc0, hCc⟩ := RGGThreshold.rbf_cpkle
  have hCcm : 0 ≤ max Cc0 0 := le_max_right _ _
  set Cc := max Cc0 0 with hCcdef
  have hCtot : 0 < 10000 * (1 + C₄ + K + Cc + Cc * K) := by
    have := mul_nonneg hCcm hK.le; linarith
  set Ctot := 10000 * (1 + C₄ + K + Cc + Cc * K) with hCtotdef
  refine ⟨16 * Ctot, 4, max (10 ^ 20) ⌈Cc⌉₊, by linarith, ?_⟩
  intro n hn p hp hp3 d hdC hd125 hd3 τ hτ H hH v hv t hproj
  -- facts about n and d
  have hn20 : (10 : ℝ) ^ 20 ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hnCc : Cc ≤ n := (Nat.le_ceil Cc).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn0 : (0 : ℝ) < n := by linarith [show (0 : ℝ) < 10 ^ 20 by norm_num]
  have hn1 : (1 : ℝ) ≤ n := by linarith [show (1 : ℝ) ≤ 10 ^ 20 by norm_num]
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9; linarith [show (3 : ℝ) ≤ 10 ^ 20 by norm_num]
  have hlogn : Real.log n ≤ n := by have := Real.log_le_sub_one_of_pos hn0; linarith
  have hlog3 : Real.log n ^ 3 ≤ 27 * n := log_cube n hn0
  have hd8 : 10 ^ 8 * (n : ℝ) ^ 2 ≤ d := big_d n hn20 d hd125
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hnn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hd0 : (0 : ℝ) < d := by linarith
  -- p
  have hp0' : (n : ℝ)⁻¹ ≤ p := by
    have h1 : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have h2 : 1 ≤ Real.log n ^ 4 := one_le_pow₀ hlog1
    have h3 : 0 ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg hn0.le _
    rw [Real.rpow_neg_one] at h1
    have h4 := le_mul_of_one_le_right h3 h2
    linarith
  have hp0 : 0 < p := lt_of_lt_of_le (inv_pos.2 hn0) hp0'
  have hnp : 1 ≤ n * p := by
    have := mul_le_mul_of_nonneg_left hp0' hn0.le; rwa [mul_inv_cancel₀ hn0.ne'] at this
  set L := Real.log (1 / p) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
  have hLn : L ≤ Real.log n := Real.log_le_log (one_div_pos.2 hp0) (by
    rw [div_le_iff₀ hp0]; linarith)
  set ℓ := 1 + Real.log n with hℓdef
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ2 : ℓ ≤ 2 * Real.log n := by linarith
  have hsl : Real.sqrt (Real.log n) ≤ ℓ := by
    have hl2 : ℓ ≤ ℓ ^ 2 := le_self_pow₀ hℓ1 (by norm_num)
    calc Real.sqrt (Real.log n) ≤ Real.sqrt (ℓ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = ℓ := Real.sqrt_sq (by linarith)
  -- zp
  obtain ⟨hz1, hz2, ha, hla, hln⟩ := RGGThreshold.rbf52_zp p hp0 hp3
  have hz3 : zp p ≤ 2 * ℓ := by
    have : Real.sqrt (2 * L) ≤ ℓ := by
      have hl2 : ℓ ^ 2 = 1 + 2 * Real.log n + Real.log n ^ 2 := by rw [hℓdef]; ring
      have hl3 : 0 ≤ Real.log n ^ 2 := sq_nonneg _
      calc Real.sqrt (2 * L) ≤ Real.sqrt (ℓ ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = ℓ := Real.sqrt_sq (by linarith)
    linarith
  -- τ
  have hd3' : 3 ≤ d := by
    have : (3 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hτb : |Real.sqrt d * τ - zp p| ≤ Cc0 * (1 + L) ^ 3 / d := by
    apply hCc d hd3' p hp0 hp3
    unfold sphMarg at hτ
    rw [map_measureReal_apply (meas_firstCoord d) measurableSet_Ici] at hτ
    rw [← hτ]; congr 1; ext y
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici]
    constructor
    · intro h; exact le_of_mul_le_mul_left h hsd
    · intro h; exact mul_le_mul_of_nonneg_left h hsd.le
  have hℓ3 : 0 ≤ ℓ ^ 3 := pow_nonneg (by linarith) 3
  set Δ := Cc * ℓ ^ 3 / d with hΔdef
  have hΔ : |Real.sqrt d * τ - zp p| ≤ Δ := by
    refine hτb.trans ?_
    rw [hΔdef]
    apply div_le_div_of_nonneg_right _ hd0.le
    have h1 : (1 + L) ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc Cc0 * (1 + L) ^ 3 ≤ Cc * (1 + L) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) 3)
      _ ≤ Cc * ℓ ^ 3 := mul_le_mul_of_nonneg_left h1 hCcm
  have hΔ0 : 0 ≤ Δ := div_nonneg (mul_nonneg hCcm hℓ3) hd0.le
  have hΔ1 : Δ ≤ 1 / 100 := by
    have h1 : ℓ ^ 3 ≤ 8 * Real.log n ^ 3 := by
      have := pow_le_pow_left₀ (by linarith) hℓ2 3
      linarith [show (2 * Real.log n) ^ 3 = 8 * Real.log n ^ 3 by ring]
    have h2 : Cc * ℓ ^ 3 ≤ n * (216 * n) := by
      calc Cc * ℓ ^ 3 ≤ n * (8 * Real.log n ^ 3) := mul_le_mul hnCc h1 hℓ3 hn0.le
        _ ≤ n * (216 * n) := mul_le_mul_of_nonneg_left (by linarith) hn0.le
    rw [hΔdef, div_le_iff₀ hd0]; linarith [show (n : ℝ) * (216 * n) = 216 * (n : ℝ) ^ 2 by ring]
  -- ε, γ
  have hsnl : Real.sqrt (n * Real.log n) ≤ n := by
    have := mul_le_mul_of_nonneg_left hlogn hn0.le
    calc _ ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [show (n : ℝ) ^ 2 = n * n by ring])
      _ = n := Real.sqrt_sq hn0.le
  set ε := 10 * Real.sqrt (n * Real.log n) / d with hεdef
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hε1 : ε ≤ 1 / 100 := by rw [hεdef, div_le_iff₀ hd0]; linarith
  set D := Real.sqrt d with hDdef
  have hD0 : 0 < D := hsd
  have hDsq : D ^ 2 = d := Real.sq_sqrt hd0.le
  have hD4 : 10 ^ 4 * (n : ℝ) ≤ D := by
    calc (10 : ℝ) ^ 4 * n = Real.sqrt ((10 ^ 4 * n) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ D := Real.sqrt_le_sqrt (by linarith [show ((10 : ℝ) ^ 4 * n) ^ 2 = 10 ^ 8 * (n : ℝ) ^ 2 by ring])
  have hDε : D * ε = 10 * Real.sqrt (n * Real.log n) / D := by
    have hD_ne : D ≠ 0 := hD0.ne'
    rw [hεdef, ← hDsq]; field_simp <;> ring
  have hγ1 : D * ε ≤ 1 / 100 := by
    rw [hDε, div_le_iff₀ hD0]; linarith
  -- u
  have hv' : (v.val : ℝ) ≤ n := by exact_mod_cast v.isLt.le
  have hu1 : (v.val : ℝ) / d ≤ 1 / 100 := by rw [div_le_iff₀ hd0]; linarith
  have hd6 : 6 ≤ d := by
    have : (6 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hvd : 2 * v.val ≤ d := by
    have : (2 * v.val : ℝ) ≤ d := by linarith
    exact_mod_cast this
  -- per-edge bounds
  have hper := fun (i : Fin n) (hvi : v < i) =>
    per_i d p τ C₄ ℓ ε Δ H v i t hvi hedge hC₄ hd6 hvd hℓ1 hu1 hε0 hε1 hγ1 hz1 hz3 hΔ hΔ1
      (hproj.1 i (by have := Fin.lt_iff_val_lt_val.1 hvi; omega))
      (hproj.1 v (by omega)) (hproj.2 v i (by omega) hvi) hla hln
  choose! Λ e hPe hee hΛ using hper
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  set S := Finset.univ.filter (fun i : Fin n => v < i) with hS
  have hcard : (S.card : ℝ) ≤ n := by
    have : S.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  set u : ℝ := (v.val : ℝ) / d with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  set γ := D * ε with hγ
  have hγ0 : 0 ≤ γ := mul_nonneg hD0.le hε0
  have hΛ' : ∀ i, v < i → |Λ i - lam p H v i| ≤ γ := hΛ
  have hsum1 : ∑ i ∈ S, e i ≤ S.card * (2 * C₄ * 4097 * ℓ ^ 4 / d) -
      u / 2 * zp p * ∑ i ∈ S, Λ i +
      (u / 2 * γ + (4 * u ^ 2 + 12 * ε) * (4 * ℓ) + 2 * Δ) * ∑ i ∈ S, |Λ i| := by
    calc ∑ i ∈ S, e i ≤ ∑ i ∈ S, (2 * C₄ * 4097 * ℓ ^ 4 / d - u / 2 * zp p * Λ i +
          (u / 2 * γ + (4 * u ^ 2 + 12 * ε) * (4 * ℓ) + 2 * Δ) * |Λ i|) :=
          Finset.sum_le_sum fun i hi => hee i (Finset.mem_filter.1 hi).2
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.mul_sum, Finset.mul_sum]
  set Lsum := ∑ i ∈ S, lam p H v i with hLsum
  set Labs := ∑ i ∈ S, |lam p H v i| with hLabs
  have hΛsum : Lsum - S.card * γ ≤ ∑ i ∈ S, Λ i := by
    have : ∑ i ∈ S, (lam p H v i - γ) ≤ ∑ i ∈ S, Λ i := Finset.sum_le_sum fun i hi => by
      have := hΛ' i (Finset.mem_filter.1 hi).2; rw [abs_le] at this; linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hLsum] at this; linarith
  have hΛabs : ∑ i ∈ S, |Λ i| ≤ Labs + S.card * γ := by
    have : ∑ i ∈ S, |Λ i| ≤ ∑ i ∈ S, (|lam p H v i| + γ) := Finset.sum_le_sum fun i hi => by
      have h1 := hΛ' i (Finset.mem_filter.1 hi).2
      have h2 := abs_sub_abs_le_abs_sub (Λ i) (lam p H v i); linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hLabs] at this; linarith
  -- weights
  have ha0 : 0 ≤ aCoef p := by
    unfold aCoef gaussPDF; exact ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  have hp1 : 0 < 1 - p := by linarith
  set κa := aCoef p / (p * (1 - p)) with hκa
  have hκa0 : 0 ≤ κa := div_nonneg ha0 (mul_pos hp0 hp1).le
  have hκa_le : κa ≤ 9 / 2 * ℓ := by
    rw [hκa, div_le_iff₀ (mul_pos hp0 hp1)]
    have hℓp : 0 ≤ ℓ * p := mul_nonneg (by linarith) hp0.le
    have : aCoef p ≤ 3 * ℓ * p := by
      have := mul_le_mul_of_nonneg_right (show zp p + 1 ≤ 3 * ℓ by linarith) hp0.le
      linarith
    have := mul_nonneg hℓp (by linarith : (0 : ℝ) ≤ 9 / 2 * (1 - p) - 3)
    linarith
  have hlam_eq : ∀ i ∈ S, lam p H v i = κa * centredAdj p H v i := by
    intro i hi
    have hvi := (Finset.mem_filter.1 hi).2
    have hp_ne : p ≠ 0 := hp0.ne'
    have hp1_ne : 1 - p ≠ 0 := hp1.ne'
    unfold lam centredAdj; rw [if_neg (ne_of_lt hvi), hκa]
    split_ifs <;> field_simp <;> ring
  have hSeq : S = tailSet n (v.val + 1) := by
    ext i; unfold tailSet
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_iff_val_lt_val]
    omega
  have hLs : |Lsum| ≤ 9 / 2 * ℓ * (K * Real.sqrt (p * n * Real.log n)) := by
    have : Lsum = κa * ∑ i ∈ tailSet n (v.val + 1), centredAdj p H v i := by
      rw [hLsum, ← hSeq, Finset.mul_sum]; exact Finset.sum_congr rfl hlam_eq
    rw [this, abs_mul, abs_of_nonneg hκa0]
    exact mul_le_mul hκa_le (hH.2.2.1 (v.val + 1) hv v) (abs_nonneg _) (by linarith)
  have hLa : Labs ≤ 9 / 2 * ℓ * (K * p * n) := by
    have : Labs = κa * ∑ i ∈ S, |centredAdj p H v i| := by
      rw [hLabs, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [hlam_eq i hi, abs_mul, abs_of_nonneg hκa0]
    rw [this]
    have h1 : ∑ i ∈ S, |centredAdj p H v i| ≤ ∑ i, |centredAdj p H v i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    exact mul_le_mul hκa_le (h1.trans (hH.1 v)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (by linarith)
  have hL0 : 0 ≤ Labs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum : ∑ i ∈ S, e i ≤ 16 * Ctot * Real.log n ^ 4 * RGGThreshold.Rerr n d p :=
    tail_bound n d p ℓ K C₄ Cc u ε γ Δ Labs Lsum (zp p) (∑ i ∈ S, e i) (∑ i ∈ S, Λ i)
      (∑ i ∈ S, |Λ i|) S.card hn0 hn1 hp0 (by linarith) hnp hd0 hD4 hℓ1 hℓ2 hsl hK hC₄ hCcm hu0
      (div_le_div_of_nonneg_right hv' hd0.le) hεdef hε0 hγ hΔ0 hΔdef hLa hL0 hLs hz1 hz3 hcard
      hΛsum hΛabs hsum1 hsnl
  have hΦ0 : ∀ i, 0 ≤ RGGThreshold.PhiS p d H v.val (RGGThreshold.tW t) v i := by
    intro i; unfold RGGThreshold.PhiS RGGThreshold.gaussCDF
    split_ifs <;> exact ProbabilityTheory.cdf_nonneg _ _
  calc ∏ i ∈ S, (RGGThreshold.sphMarg (d - v.val)).real (RGGThreshold.agreeI τ H v t i)
      ≤ ∏ i ∈ S, (RGGThreshold.PhiS p d H v.val (RGGThreshold.tW t) v i * Real.exp (e i)) :=
        Finset.prod_le_prod (fun i _ => measureReal_nonneg)
          (fun i hi => hPe i (Finset.mem_filter.1 hi).2)
    _ = (∏ i ∈ S, RGGThreshold.PhiS p d H v.val (RGGThreshold.tW t) v i) *
          Real.exp (∑ i ∈ S, e i) := by rw [Finset.prod_mul_distrib, Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsum)
          (Finset.prod_nonneg fun i _ => hΦ0 i)
