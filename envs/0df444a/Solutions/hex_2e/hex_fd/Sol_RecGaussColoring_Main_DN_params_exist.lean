-- Prove2me | solution 1 for RecGaussColoring.Main.DN.params_exist
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:33:34.920138+00:00
-- url     : https://prove2.me/submissions/a1ecad6b-5df6-43dc-bfeb-e62aaccbe7db

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN1

open RecGaussColoring.Main RecGaussColoring.Main.DN Filter

lemma iroot_bounds (x Q : ℕ) (hQ : 1 ≤ Q) :
    ((iroot x Q : ℕ) : ℝ) ≤ (x : ℝ) ^ ((Q : ℝ)⁻¹) ∧
      (x : ℝ) ^ ((Q : ℝ)⁻¹) < (iroot x Q : ℝ) + 1 := by
  have hspec : iroot x Q ^ Q ≤ x := by
    unfold iroot
    exact Nat.findGreatest_spec (P := fun r => r ^ Q ≤ x) (Nat.zero_le x)
      (by rw [zero_pow (by omega)]; exact Nat.zero_le _)
  have hup : x < (iroot x Q + 1) ^ Q := by
    by_cases hr : iroot x Q + 1 ≤ x
    · have := Nat.findGreatest_is_greatest (P := fun r => r ^ Q ≤ x) (n := x)
        (k := iroot x Q + 1) (by unfold iroot; omega) hr
      simpa using this
    · have := Nat.le_self_pow (n := Q) (by omega) (iroot x Q + 1)
      omega
  have hQ0 : Q ≠ 0 := by omega
  constructor
  · rw [← Real.pow_rpow_inv_natCast (Nat.cast_nonneg (iroot x Q)) hQ0]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hspec) (by positivity)
  · have h1 : ((iroot x Q : ℝ) + 1) = (((iroot x Q : ℝ) + 1) ^ Q) ^ ((Q : ℝ)⁻¹) :=
      (Real.pow_rpow_inv_natCast (by positivity) hQ0).symm
    rw [h1]
    exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hup) (by positivity)

lemma npow_rpow (n a Q : ℕ) :
    ((n ^ a : ℕ) : ℝ) ^ ((Q : ℝ)⁻¹) = (n : ℝ) ^ ((a : ℝ) / Q) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), div_eq_mul_inv]

lemma ev_ge (d M : ℝ) (hd : 0 < d) : ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) ^ d :=
  ((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M

lemma ev_gap (p q : ℝ) (hpq : p < q) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ p + 1 ≤ (n : ℝ) ^ q := by
  set p' := max p 0
  have hp'q : p' < q := max_lt hpq hq
  filter_upwards [ev_ge (q - p') 2 (by linarith), eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (n : ℝ) ^ p ≤ (n : ℝ) ^ p' := Real.rpow_le_rpow_of_exponent_le hn1' (le_max_left _ _)
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ p' := Real.one_le_rpow hn1' (le_max_right _ _)
  have h3 : (n : ℝ) ^ q = (n : ℝ) ^ p' * (n : ℝ) ^ (q - p') := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  rw [h3]
  nlinarith

theorem params_exist' (θ θ' η : ℝ) (hθ' : 0 < θ') (hθθ : θ' < θ) (hθ1 : θ' < 1 / 2) (hη : 0 < η) :
    ∃ Q aOut aPsi n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      1 ≤ iroot (n ^ aPsi) Q ∧ 2 * n ≤ iroot (n ^ aOut) Q ^ 2 * iroot (n ^ aPsi) Q ∧
      (n : ℝ) ^ θ' ≤ (iroot (n ^ aOut) Q : ℝ) ∧ (iroot (n ^ aOut) Q : ℝ) ≤ (n : ℝ) ^ (θ' + η) ∧
      (iroot (n ^ aOut) Q : ℝ) ≤ (n : ℝ) ^ θ ∧
      (n : ℝ) ^ (1 - 2 * θ' - 2 * η) ≤ (iroot (n ^ aPsi) Q : ℝ) ∧
      (iroot (n ^ aPsi) Q : ℝ) ≤ (n : ℝ) ^ (1 - 2 * θ') := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (lt_min (by linarith : θ' < θ' + η) hθθ)
  have ha2a : (a : ℝ) < θ' + η := lt_of_lt_of_le ha2 (min_le_left _ _)
  have ha2b : (a : ℝ) < θ := lt_of_lt_of_le ha2 (min_le_right _ _)
  have hmax : max (max (1 - 2 * (a : ℝ)) (1 - 2 * θ' - 2 * η)) 0 < 1 - 2 * θ' :=
    max_lt (max_lt (by linarith) (by linarith)) (by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hmax
  have hb0 : (0 : ℝ) < b := lt_of_le_of_lt (le_max_right _ _) hb1
  have hb1a : 1 - 2 * (a : ℝ) < b :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hb1
  have hb1b : 1 - 2 * θ' - 2 * η < (b : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hb1
  have ha0 : (0 : ℝ) < a := by linarith
  set A : ℝ := (a : ℝ)
  set B : ℝ := (b : ℝ)
  refine ⟨a.den * b.den, a.num.toNat * b.den, b.num.toNat * a.den, ?_⟩
  have hQ : 1 ≤ a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  have hcastnum : ∀ q : ℚ, (0 : ℝ) < q → (((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ)) := by
    intro q hq
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hq'.le)
    exact_mod_cast this
  have hA : ((a.num.toNat * b.den : ℕ) : ℝ) / ((a.den * b.den : ℕ) : ℝ) = A := by
    push_cast
    rw [hcastnum a ha0]
    simp only [A, Rat.cast_def]
    have : (b.den : ℝ) ≠ 0 := by positivity
    have : (a.den : ℝ) ≠ 0 := by positivity
    field_simp
  have hB : ((b.num.toNat * a.den : ℕ) : ℝ) / ((a.den * b.den : ℕ) : ℝ) = B := by
    push_cast
    rw [hcastnum b hb0]
    simp only [B, Rat.cast_def]
    have : (b.den : ℝ) ≠ 0 := by positivity
    have : (a.den : ℝ) ≠ 0 := by positivity
    field_simp
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (2 : ℝ) ≤ (n : ℝ) ^ A ∧ (2 : ℝ) ≤ (n : ℝ) ^ B ∧
      (16 : ℝ) ≤ (n : ℝ) ^ (2 * A + B - 1) ∧ (n : ℝ) ^ θ' + 1 ≤ (n : ℝ) ^ A ∧
      (n : ℝ) ^ (1 - 2 * θ' - 2 * η) + 1 ≤ (n : ℝ) ^ B :=
    (eventually_ge_atTop 1).and ((ev_ge A 2 ha0).and ((ev_ge B 2 hb0).and
      ((ev_ge (2 * A + B - 1) 16 (by linarith)).and
      ((ev_gap θ' A ha1 ha0).and (ev_gap _ B hb1b hb0)))))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hn1, hA2, hB2, h16, hgA, hgB⟩ := hn₀ n hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set Q := a.den * b.den
  obtain ⟨hk1, hk2⟩ := iroot_bounds (n ^ (a.num.toNat * b.den)) Q hQ
  obtain ⟨hp1, hp2⟩ := iroot_bounds (n ^ (b.num.toNat * a.den)) Q hQ
  rw [npow_rpow, hA] at hk1 hk2
  rw [npow_rpow, hB] at hp1 hp2
  set kk := iroot (n ^ (a.num.toNat * b.den)) Q
  set ps := iroot (n ^ (b.num.toNat * a.den)) Q
  have hps1 : 1 ≤ ps := by
    have : (0 : ℝ) < ps := by linarith
    exact_mod_cast this
  refine ⟨hps1, ?_, by linarith, ?_, ?_, by linarith, ?_⟩
  · have hk2' : (n : ℝ) ^ A / 2 ≤ kk := by linarith
    have hp2' : (n : ℝ) ^ B / 2 ≤ ps := by linarith
    have e : (n : ℝ) ^ (2 * A + B - 1) * n = (n : ℝ) ^ A * (n : ℝ) ^ A * (n : ℝ) ^ B := by
      rw [← Real.rpow_add_one hn0.ne', ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      congr 1; ring
    have m1 : ((n : ℝ) ^ A / 2) ^ 2 ≤ (kk : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk2' 2
    have m2 : ((n : ℝ) ^ A / 2) ^ 2 * ((n : ℝ) ^ B / 2) ≤ (kk : ℝ) ^ 2 * ps :=
      mul_le_mul m1 hp2' (by positivity) (by positivity)
    have m3 : 16 * (n : ℝ) ≤ (n : ℝ) ^ (2 * A + B - 1) * n :=
      mul_le_mul_of_nonneg_right h16 (Nat.cast_nonneg _)
    have : (2 * n : ℝ) ≤ (kk : ℝ) ^ 2 * ps := by nlinarith
    exact_mod_cast this
  · exact le_trans hk1 (Real.rpow_le_rpow_of_exponent_le hn1' ha2a.le)
  · exact le_trans hk1 (Real.rpow_le_rpow_of_exponent_le hn1' ha2b.le)
  · exact le_trans hp1 (Real.rpow_le_rpow_of_exponent_le hn1' hb2.le)

end RecGaussColoring.Main.DN1

open RecGaussColoring.Main RecGaussColoring.Main.DN

theorem solution (θ θ' η : ℝ) (hθ' : 0 < θ') (hθθ : θ' < θ) (hθ1 : θ' < 1 / 2) (hη : 0 < η) :
    ∃ Q aOut aPsi n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      1 ≤ iroot (n ^ aPsi) Q ∧ 2 * n ≤ iroot (n ^ aOut) Q ^ 2 * iroot (n ^ aPsi) Q ∧
      (n : ℝ) ^ θ' ≤ (iroot (n ^ aOut) Q : ℝ) ∧ (iroot (n ^ aOut) Q : ℝ) ≤ (n : ℝ) ^ (θ' + η) ∧
      (iroot (n ^ aOut) Q : ℝ) ≤ (n : ℝ) ^ θ ∧
      (n : ℝ) ^ (1 - 2 * θ' - 2 * η) ≤ (iroot (n ^ aPsi) Q : ℝ) ∧
      (iroot (n ^ aPsi) Q : ℝ) ≤ (n : ℝ) ^ (1 - 2 * θ') :=
  RecGaussColoring.Main.DN1.params_exist' θ θ' η hθ' hθθ hθ1 hη
