-- Prove2me | solution 1 for TernaryGoldbach.MinorArcs.typeII_b_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T20:10:58.090632+00:00
-- url     : https://prove2.me/submissions/8c439581-cf07-41ce-8b9c-ae8c8164fa25
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_63.hex_05.Def_BookBridgeII
import Definitions.hex_1c.hex_ea.Def_TG29c1
import Definitions.hex_2d.hex_db.Def_TG29c2
import Definitions.hex_94.hex_c6.Def_TG29c3
import Definitions.hex_19.hex_14.Def_TG29c4
import Definitions.hex_72.hex_28.Def_TG29c5
import Definitions.hex_a3.hex_ed.Def_TG29c6
import Definitions.hex_11.hex_82.Def_TG28c
import Definitions.hex_c4.hex_f0.Def_TG28b2
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_3d.hex_61.Def_TG2_Circle
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
import Theorems.hex_4d.hex_4f.Thm_Helfgott_div_totient_lt_book
import Theorems.hex_b1.hex_98.Thm_TernaryGoldbach_MinorArcs_typeII_641_book
set_option maxHeartbeats 4000000
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]
theorem div_totient_le_F0_book {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 6e6 ≤ T) (hqT : (q : ℝ) ≤ T / 6) :
    (q : ℝ) / Nat.totient q ≤ a1F0 (Real.log T) := by
  have hT0 : 0 < T := by linarith
  have h1 := Helfgott.div_totient_lt_book hq (by linarith) hqT
  have hl : 13.81 ≤ Real.log (T / 6) := log_1e6_ge.trans (Real.log_le_log (by norm_num) (by linarith))
  have hll : 2.625 ≤ Real.log (Real.log (T / 6)) :=
    log_1381_ge.trans (Real.log_le_log (by norm_num) hl)
  have hg := exp_gamma_le_sharp
  have h2 : 2.50637 / Real.log (Real.log (T / 6)) ≤ 0.9549 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : rexp eulerMascheroniConstant * Real.log (Real.log (T / 6)) ≤
      1.7882 * Real.log (Real.log (T / 6)) := mul_le_mul_of_nonneg_right hg (by linarith)
  have h4 : Real.log (Real.log (T / 6)) ≤ Real.log (Real.log T - 1.7917) := by
    rw [Real.log_div hT0.ne' (by norm_num)] at hl ⊢
    exact Real.log_le_log (by linarith) (by linarith [log6_ge])
  unfold a1F0; linarith

theorem b_M1_le_book {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : (q : ℝ) ≤ T / 6) (hδq : 8 * (T / 6) < |δ| * q) :
    4 * T ^ 3 * √(2 / |δ| / (2 * Nat.totient q)) *
      √((Real.log (T ^ 3 / (U2 T * (8 * |δ| * q))) +
        Real.log (|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4) *
          (Real.log (Real.log (T ^ 3 / U2 T / (|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4))) -
            Real.log (Real.log (8 * |δ| * q / (|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4))))) *
        (0.15107 * Real.log (T ^ 3 / (U2 T * (8 * |δ| * q))) + 0.0231 +
          2 * zeta3 * √(T ^ 3 / (8 * |δ| * q)) / U2 T)) ≤
    √(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) * (T ^ 2 * √T) := by
  obtain ⟨hD1, hD2⟩ := b_facts hT h hδq
  obtain ⟨he1, he2⟩ := eps1_bounds hT
  have hT0 : 0 < T := by linarith
  have hU := U2_ge' hT
  have hU0 : (0 : ℝ) < U2 T := by linarith
  have hxU := xU2_le hT
  have hq1 : 1 ≤ q := h.1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
  have hδ0 : 0 < |δ| := by
    by_contra hh; push Not at hh
    have : |δ| * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hq0.le
    linarith
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  set ε := T ^ 3 / (2 * U2 T * Q2 T) with hεdef
  set D := |δ| * q with hDdef
  have hD0 : 0 < D := by linarith
  -- `u = 3D/4T ≥ 1`.
  set u := 3 * D / (4 * T) with hudef
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ (by positivity)]; linarith
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log u with hℓdef
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hu1
  have hexp : rexp ℓ = u := Real.exp_log hu0
  have hDu : D = 4 * T / 3 * u := by rw [hudef]; field_simp
  -- `8D ≤ x/U`.
  have h8D : 8 * D ≤ T ^ 3 / U2 T := by
    have : 8 * D ≤ 2792 * T := by linarith
    have : 2792 * T ≤ T ^ 2 / 1225 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith [xU2_ge hT]
  have h8D' : 8 * |δ| * q = 8 * D := by rw [hDdef]; ring
  -- `Λ`.
  set Λ := Real.log (T ^ 3 / (U2 T * (8 * |δ| * q)))
  have hΛ0 : 0 ≤ Λ := by
    apply Real.log_nonneg
    rw [h8D', le_div_iff₀ (by positivity), one_mul]
    rw [le_div_iff₀ hU0] at h8D; linarith
  have hΛ : Λ ≤ L - 9.4778 - ℓ := by
    have h1 : T ^ 3 / (U2 T * (8 * |δ| * q)) ≤ T / (13066.56 * u) := by
      rw [h8D', div_le_div_iff₀ (by positivity) (by positivity), hDu]
      have : 13066.56 * T ^ 2 * u ≤ U2 T * (8 * (4 * T / 3 * u)) := by
        have := mul_le_mul_of_nonneg_right hU (by positivity : (0 : ℝ) ≤ 8 * (4 * T / 3 * u))
        nlinarith
      have hT3 : T ^ 3 = T * T ^ 2 := by ring
      rw [hT3]; nlinarith [mul_le_mul_of_nonneg_left this hT0.le]
    have h2 : Real.log (T / (13066.56 * u)) = L - Real.log 13066.56 - ℓ := by
      rw [Real.log_div hT0.ne' (by positivity), Real.log_mul (by norm_num) hu0.ne']; ring
    have : Λ ≤ Real.log (T / (13066.56 * u)) := Real.log_le_log (by positivity) h1
    linarith [log_13066_ge]
  -- `c`.
  set c := D * (1 + ε) / 4 with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; nlinarith
  have hcup : c ≤ T * u / 2.6259 := by
    rw [hcdef, hDu, le_div_iff₀ (by norm_num)]; nlinarith [mul_pos hT0 hu0]
  have hclo : 0.380816 * (T * u) ≤ c := by rw [hcdef, hDu]; nlinarith [mul_pos hT0 hu0]
  have hlc : Real.log c ≤ L + ℓ - 0.9654 := by
    have := Real.log_le_log (by linarith) hcup
    rw [Real.log_div (show T * u ≠ 0 by positivity) (show (2.6259 : ℝ) ≠ 0 by norm_num),
      Real.log_mul hT0.ne' hu0.ne'] at this
    linarith [log_2_6259_ge]
  have hlc0 : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hinU : T ^ 3 / U2 T / c ≤ T / (466.49 * u) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 466.49 * T ^ 2 * u ≤ U2 T * c := by
      have h1 := mul_le_mul hU hclo (by positivity) (by positivity)
      nlinarith [mul_pos hT0 hu0]
    have hT3 : T ^ 3 = T * T ^ 2 := by ring
    rw [hT3]; nlinarith [mul_le_mul_of_nonneg_left this hT0.le]
  have hlin : Real.log (T ^ 3 / U2 T / c) ≤ L - 6.1452 := by
    have h1 := Real.log_le_log (by positivity) hinU
    have h2 : Real.log (T / (466.49 * u)) = L - Real.log 466.49 - ℓ := by
      rw [Real.log_div hT0.ne' (by positivity), Real.log_mul (by norm_num) hu0.ne']; ring
    linarith [log_466_ge]
  have h8c : 8 * |δ| * q / c = 32 / (1 + ε) := by rw [h8D', hcdef]; field_simp; ring
  have h8c' : 28.0099 ≤ 8 * |δ| * q / c := by
    rw [h8c, le_div_iff₀ (by linarith)]; nlinarith
  have hll8 : 1.2037 ≤ Real.log (Real.log (8 * |δ| * q / c)) := by
    have h1 : 3.3325 ≤ Real.log (8 * |δ| * q / c) :=
      log_28_ge.trans (Real.log_le_log (by norm_num) h8c')
    exact log_3_3325_ge.trans (Real.log_le_log (by norm_num) h1)
  have hcin : 8 * |δ| * q / c ≤ T ^ 3 / U2 T / c :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hbr0 : 0 ≤ Real.log (Real.log (T ^ 3 / U2 T / c)) - Real.log (Real.log (8 * |δ| * q / c)) := by
    have h1 : 0 < Real.log (8 * |δ| * q / c) := Real.log_pos (by linarith)
    exact sub_nonneg.2 (Real.log_le_log h1 (Real.log_le_log (by linarith) hcin))
  have hbr : Real.log (Real.log (T ^ 3 / U2 T / c)) - Real.log (Real.log (8 * |δ| * q / c)) ≤
      bG L := by
    have h1 : 0 < Real.log (T ^ 3 / U2 T / c) :=
      Real.log_pos (by linarith)
    have := Real.log_le_log h1 hlin
    unfold bG; linarith
  have hG0 : 0 ≤ bG L := hbr0.trans hbr
  set Φ := Real.log c * (Real.log (Real.log (T ^ 3 / U2 T / c)) -
    Real.log (Real.log (8 * |δ| * q / c)))
  have hΦ0 : 0 ≤ Φ := mul_nonneg hlc0 hbr0
  have hΦ : Φ ≤ (L - 0.9654 + ℓ) * bG L := mul_le_mul (by linarith) hbr hbr0 (by linarith)
  have hX0def : bX0 L = (L - 9.4778) + (L - 0.9654) * bG L := rfl
  have hX : Λ + Φ ≤ bX0 L + bG L * ℓ := by rw [hX0def]; nlinarith
  have hX0G : 14 * bG L ≤ bX0 L := by rw [hX0def]; nlinarith
  have hX0 : 0 ≤ bX0 L := by linarith
  -- `B`.
  have hz := zeta3_le
  have hz0 := zeta3_nonneg
  have hBz : 2 * zeta3 * √(T ^ 3 / (8 * |δ| * q)) / U2 T ≤ 0.0135 := by
    have h1 : √(T ^ 3 / (8 * |δ| * q)) ≤ 0.30619 * T := by
      rw [Real.sqrt_le_left (by positivity), h8D', div_le_iff₀ (by positivity)]
      have hT3 : T ^ 3 = T * T ^ 2 := by ring
      rw [hT3]; nlinarith [mul_pos hT0 (mul_pos hT0 hT0)]
    rw [div_le_iff₀ hU0]
    have := mul_le_mul hz h1 (Real.sqrt_nonneg _) (by norm_num)
    nlinarith
  set B := 0.15107 * Λ + 0.0231 + 2 * zeta3 * √(T ^ 3 / (8 * |δ| * q)) / U2 T
  have hB0def : bB0 L = 0.15107 * (L - 9.4778) + 0.0366 := rfl
  have hB0 : 0 ≤ B := by simp only [B]; positivity
  have hB : B ≤ bB0 L := by simp only [B]; rw [hB0def]; nlinarith
  have hBB0 : 0 ≤ bB0 L := hB0.trans hB
  -- `F`.
  have hF := div_totient_le_F0_book hq1 hT hq
  have hF0 : 0 ≤ a1F0 L := le_trans (by positivity) hF
  -- Assemble.
  have hdec : bX0 L + bG L * ℓ ≤ bX0 L * u := by
    rw [← hexp]
    have := Real.add_one_le_exp ℓ
    nlinarith
  have hkey : 16 * (1 / (|δ| * Nat.totient q)) * ((Λ + Φ) * B) ≤
      12 * a1F0 L * bX0 L * bB0 L / T := by
    have h2 : ((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B) ≤ a1F0 L * (bX0 L * u) * bB0 L := by
      have h3 : (Λ + Φ) * B ≤ (bX0 L * u) * bB0 L :=
        mul_le_mul (hX.trans hdec) hB hB0 (by positivity)
      calc ((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B) ≤ a1F0 L * ((bX0 L * u) * bB0 L) :=
            mul_le_mul hF h3 (mul_nonneg (by linarith) hB0) hF0
        _ = _ := by ring
    calc 16 * (1 / (|δ| * Nat.totient q)) * ((Λ + Φ) * B)
        = 16 * (((q : ℝ) / Nat.totient q) * ((Λ + Φ) * B)) / D := by rw [hDdef]; field_simp
      _ ≤ 16 * (a1F0 L * (bX0 L * u) * bB0 L) / D := by gcongr
      _ = 12 * a1F0 L * bX0 L * bB0 L / T := by rw [hDu]; field_simp; ring
  have e1 : 4 * T ^ 3 * √(2 / |δ| / (2 * Nat.totient q)) * √((Λ + Φ) * B) =
      T ^ 3 * √(16 * (1 / (|δ| * Nat.totient q)) * ((Λ + Φ) * B)) := by
    have e0 : 2 / |δ| / (2 * Nat.totient q) = 1 / (|δ| * Nat.totient q) := by field_simp
    rw [e0, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 16 * (1 / (|δ| * Nat.totient q)))
      ((Λ + Φ) * B), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16) (1 / (|δ| * Nat.totient q)),
      show √(16 : ℝ) = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [e1]
  have hsT : 0 < √T := Real.sqrt_pos.2 hT0
  calc T ^ 3 * √(16 * (1 / (|δ| * Nat.totient q)) * ((Λ + Φ) * B))
      ≤ T ^ 3 * √(12 * a1F0 L * bX0 L * bB0 L / T) := by gcongr
    _ = √(12 * a1F0 L * bX0 L * bB0 L) * (T ^ 2 * √T) := by
        rw [Real.sqrt_div' _ hT0.le]
        have : T ^ 3 = T ^ 2 * √T * √T := by rw [mul_assoc, Real.mul_self_sqrt hT0.le]; ring
        rw [this]; field_simp

theorem b_M2_le_book {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : (q : ℝ) ≤ T / 6) (hδq : 8 * (T / 6) < |δ| * q) :
    4 * √(kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q)) *
      (2 * √(T ^ 3 / U2 T) + √(Real.log (|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4)) *
        (2 * rexp 1 * √(|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4) +
          4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T /
            (|δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4))))) ≤
    4 * √(0.24083 * a1F0 (Real.log T) / 2) * (0.057144 + 0.0848 * √(Real.log T + 4.603)) *
      (T ^ 2 * √T) := by
  obtain ⟨hD1, hD2⟩ := b_facts hT h hδq
  obtain ⟨he1, he2⟩ := eps1_bounds hT
  have hT0 : 0 < T := by linarith
  have hU0 := U2_pos hT
  have hxU := xU2_le hT
  have hq1 : 1 ≤ q := h.1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
  set L := Real.log T
  have hL := fifteen_six_le_log hT
  have hsT := sqrt_ge_2449 hT
  have hκ := kap1_le_second hT
  have hκ0 : 0 ≤ kap1 (T ^ 3) (U2 T) (V2 T) := by unfold kap1; have := zeta3_nonneg; positivity
  have hF := div_totient_le_F0_book hq1 hT hq
  have hF0 : 0 ≤ a1F0 L := le_trans (by positivity) hF
  set ε := T ^ 3 / (2 * U2 T * Q2 T)
  set D := |δ| * q
  have hD0 : 0 < D := by linarith
  set c := D * (1 + ε) / 4 with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; nlinarith
  have hcup : c ≤ 99.68 * T := by rw [hcdef]; nlinarith
  -- first factor.
  have hA : √(kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q)) ≤
      √(0.24083 * a1F0 L / 2) * (T * √T) := by
    have e : kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q) =
        kap1 (T ^ 3) (U2 T) (V2 T) * ((q : ℝ) / Nat.totient q) / 2 * T ^ 3 := by field_simp
    rw [e, Real.sqrt_mul (by positivity)]
    have hT3 : √(T ^ 3) = T * √T := by
      rw [show T ^ 3 = T ^ 2 * T by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hT0.le]
    rw [hT3]; gcongr
  -- second factor.
  have hB1 : 2 * √(T ^ 3 / U2 T) ≤ 0.057144 * T := by
    have : √(T ^ 3 / U2 T) ≤ 0.028572 * T := by
      rw [Real.sqrt_le_left (by positivity)]
      have : T ^ 2 / 1224.99 ≤ (0.028572 * T) ^ 2 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg T]
      linarith
    linarith
  have hB2 : √(Real.log c) ≤ √(L + 4.603) := by
    apply Real.sqrt_le_sqrt
    have := Real.log_le_log (by linarith) hcup
    rw [Real.log_mul (by norm_num) hT0.ne'] at this
    linarith [log_99_le]
  have hB3 : 2 * rexp 1 * √c ≤ 0.02217 * T := by
    have h1 : √c ≤ 9.9841 * √T := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hT0.le]; nlinarith
    have he := Real.exp_one_lt_d9
    have h2 : √T * √T = T := Real.mul_self_sqrt hT0.le
    have : 0 ≤ √c := Real.sqrt_nonneg _
    nlinarith
  have h8c : 28.0099 ≤ 8 * D / c := by
    rw [hcdef, show 8 * D / (D * (1 + ε) / 4) = 32 / (1 + ε) by field_simp; ring,
      le_div_iff₀ (by linarith)]; nlinarith
  have h8D : 8 * D ≤ T ^ 3 / U2 T := by
    have : 8 * D ≤ 2792 * T := by linarith
    have : 2792 * T ≤ T ^ 2 / 1225 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith [xU2_ge hT]
  have hlin0 : 3.3325 ≤ Real.log (T ^ 3 / U2 T / c) :=
    log_28_ge.trans (Real.log_le_log (by norm_num) (h8c.trans
      (div_le_div_of_nonneg_right h8D (by linarith))))
  have hB4 : 4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / c)) ≤ 0.06263 * T := by
    have : √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / c)) ≤ 0.015657 * T := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by linarith)]
      have : T ^ 3 / U2 T ≤ (0.015657 * T) ^ 2 * 3.3325 := by
        have : T ^ 2 / 1224.99 ≤ (0.015657 * T) ^ 2 * 3.3325 := by
          rw [div_le_iff₀ (by norm_num)]; nlinarith [sq_nonneg T]
        linarith
      nlinarith [sq_nonneg (0.015657 * T)]
    linarith
  have hsum : 2 * √(T ^ 3 / U2 T) + √(Real.log c) * (2 * rexp 1 * √c +
      4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / c))) ≤
      (0.057144 + 0.0848 * √(L + 4.603)) * T := by
    have h1 : √(Real.log c) * (2 * rexp 1 * √c + 4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / c))) ≤
        √(L + 4.603) * (0.0848 * T) :=
      mul_le_mul hB2 (by linarith) (by positivity) (Real.sqrt_nonneg _)
    nlinarith
  calc 4 * √(kap1 (T ^ 3) (U2 T) (V2 T) * q * T ^ 3 / (2 * Nat.totient q)) *
        (2 * √(T ^ 3 / U2 T) + √(Real.log c) * (2 * rexp 1 * √c +
          4 * √(T ^ 3 / U2 T / Real.log (T ^ 3 / U2 T / c))))
      ≤ 4 * (√(0.24083 * a1F0 L / 2) * (T * √T)) * ((0.057144 + 0.0848 * √(L + 4.603)) * T) := by
        gcongr
    _ = _ := by ring

end TernaryGoldbach.MinorArcs

theorem solution {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : (q : ℝ) ≤ T / 6)
    (hδ8 : 8 < |δ|) (hδq : 8 * (T / 6) < |δ| * q) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) +
        bSEC (Real.log T)) * (T ^ 2 * √T) := by
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  have hTpos : 0 < T := by linarith
  rw [Bridge.typeII_coe (hx := by positivity)]
  obtain ⟨hD1, hD2⟩ := b_facts hT h hδq
  obtain ⟨he1, he2⟩ := eps1_bounds hT
  have hT0 : 0 < T := by linarith
  obtain ⟨hq1, hcop, ⟨k, h2α⟩, hδQ, hqQ⟩ := h
  have hQ0 : 0 < Q2 T := by unfold Q2; positivity
  have he := Real.exp_one_lt_d9
  have hxU := xU2_ge hT
  have hρ1 : T / 6 / Q2 T < 1 := by
    unfold Q2; rw [div_lt_one (by positivity)]; nlinarith
  have hqρ : (q : ℝ) ≤ T / 6 / Q2 T * Q2 T := by rw [div_mul_cancel₀ _ hQ0.ne']; exact hq
  have hδq0 : 0 < |δ| * q := by linarith
  have key := typeII_641_book (θ := 8) (ρ := T / 6 / Q2 T) (U := U2 T) (V := V2 T) hq1 hcop h2α hδQ hδ8.le (by positivity)
    (x_le_Q2_sq hT) hρ1 hqρ (one_le_U2 hT) (by linarith [V2_ge_2e6 hT])
    (by have := V2_le hT0; nlinarith)
    (by
      have : 8 * |δ| * q ≤ 2792 * T := by nlinarith
      have : 2792 * T ≤ T ^ 2 / 1225 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
      nlinarith)
    (by
      have h1 : (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4 * rexp 1 ≤ 8 := by nlinarith [Real.exp_pos 1]
      have h2 := mul_le_mul_of_nonneg_left h1 hδq0.le
      have e : |δ| * q * (1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4 * rexp 1 =
          |δ| * q * ((1 + T ^ 3 / (2 * U2 T * Q2 T)) / 4 * rexp 1) := by ring
      rw [e]; linarith)
  have hh : Approx2 α (T ^ 3) δ a q (Q2 T) := ⟨hq1, hcop, ⟨k, h2α⟩, hδQ, hqQ⟩
  have h1 := b_M1_le_book hT hh hq hδq
  have h2 := b_M2_le_book hT hh hq hδq
  have h3 := b_M3_le hT hh hq hδq
  have h4 := a1_M4_le hT
  simp only at key
  refine key.trans ?_
  have e : (√(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) +
      bSEC (Real.log T)) * (T ^ 2 * √T) =
      √(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) * (T ^ 2 * √T) +
      4 * √(0.24083 * a1F0 (Real.log T) / 2) * (0.057144 + 0.0848 * √(Real.log T + 4.603)) *
        (T ^ 2 * √T) +
      4 * (0.49075 * (0.612373 * (3.4658 * √(Real.log T + 2.3672)) +
        0.0019072 * (√(2 * Real.log T - 7.1106) * (Real.log T - 6.0119)) +
        0.70712 * 1.73207 * (√(Real.log T - 1.0986) + 1 / √(Real.log T - 1.0986)) +
        0.02158 * √(2 * Real.log T - 7.1106))) * (T ^ 2 * √T) +
      8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) * (T ^ 2 * √T) := by
    unfold bSEC; ring
  rw [e]
  linarith
