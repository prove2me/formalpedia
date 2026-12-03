-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:49.219154+00:00
-- url     : https://prove2.me/submissions/c42afda6-be66-497c-9373-248beb6ec7d4

import Definitions.hex_ac.hex_57.Def_QuantumSepPoly_Frobenius_Quartic
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators
open QuantumSepPoly.Frobenius

private lemma amplitude_nonneg {d : ℕ} (hd : 0 < d) {κ : ℝ}
    {x : Vec d} (hx : AmplitudeBound κ x) : 0 ≤ κ :=
  (norm_nonneg (x ⟨0, hd⟩)).trans (hx ⟨0, hd⟩)

private lemma entry_nonneg {d : ℕ} (M : Bip d) : 0 ≤ maxEntry M := by
  unfold maxEntry
  rw [Finset.le_sup'_iff]
  exact ⟨none, Finset.mem_univ _, le_rfl⟩

private lemma entry_le {d : ℕ} (M : Bip d) (i j : Fin d × Fin d) :
    ‖M i j‖ ≤ maxEntry M := by
  unfold maxEntry
  rw [Finset.le_sup'_iff]
  exact ⟨some (i,j), Finset.mem_univ _, le_rfl⟩

private lemma tensor_bound {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {x y : Vec d} (hx : AmplitudeBound κ x) (hy : AmplitudeBound κ y)
    (i : Fin d × Fin d) : ‖tensorVec x y i‖ ≤ κ ^ 2 := by
  dsimp [tensorVec]
  rw [norm_mul, pow_two]
  exact mul_le_mul (hx i.1) (hy i.2) (norm_nonneg _) hκ

private lemma tensor_difference {d : ℕ} {κ ε : ℝ} (hκ : 0 ≤ κ)
    {x y w z : Vec d} (hy : AmplitudeBound κ y) (hw : AmplitudeBound κ w)
    (hxw : CloseCoordinates ε x w) (hyz : CloseCoordinates ε y z)
    (i : Fin d × Fin d) : ‖tensorVec x y i - tensorVec w z i‖ ≤ 2 * κ * ε := by
  change ‖x i.1 * y i.2 - w i.1 * z i.2‖ ≤ _
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hxw i.1)
  calc
    ‖x i.1 * y i.2 - w i.1 * z i.2‖ =
        ‖(x i.1 - w i.1) * y i.2 + w i.1 * (y i.2 - z i.2)‖ := by congr 1; ring
    _ ≤ ‖(x i.1 - w i.1) * y i.2‖ + ‖w i.1 * (y i.2 - z i.2)‖ := norm_add_le _ _
    _ = ‖x i.1 - w i.1‖ * ‖y i.2‖ + ‖w i.1‖ * ‖y i.2 - z i.2‖ := by simp only [norm_mul]
    _ ≤ ε * κ + κ * ε := add_le_add
        (mul_le_mul (hxw i.1) (hy i.2) (norm_nonneg _) hε)
        (mul_le_mul (hw i.1) (hyz i.2) (norm_nonneg _) hκ)
    _ = 2 * κ * ε := by ring

private lemma quadratic_entry_difference {d : ℕ} (M : Bip d) {κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) {x y w z : Vec d}
    (hx : AmplitudeBound κ x) (hy : AmplitudeBound κ y)
    (hw : AmplitudeBound κ w) (hz : AmplitudeBound κ z)
    (hxw : CloseCoordinates ε x w) (hyz : CloseCoordinates ε y z)
    (i j : Fin d × Fin d) :
    ‖star (tensorVec x y i) * M i j * tensorVec x y j -
      star (tensorVec w z i) * M i j * tensorVec w z j‖ ≤
      4 * maxEntry M * κ ^ 3 * ε := by
  have hm := entry_nonneg M
  have hi := tensor_difference hκ hy hw hxw hyz i
  have hj := tensor_difference hκ hy hw hxw hyz j
  have hix := tensor_bound hκ hx hy i
  have hjx := tensor_bound hκ hx hy j
  have hiw := tensor_bound hκ hw hz i
  have hjw := tensor_bound hκ hw hz j
  calc
    ‖star (tensorVec x y i) * M i j * tensorVec x y j -
        star (tensorVec w z i) * M i j * tensorVec w z j‖ =
      ‖star (tensorVec x y i - tensorVec w z i) * M i j * tensorVec x y j +
        star (tensorVec w z i) * M i j * (tensorVec x y j - tensorVec w z j)‖ := by
          rw [star_sub]; congr 1; ring
    _ ≤ ‖star (tensorVec x y i - tensorVec w z i) * M i j * tensorVec x y j‖ +
        ‖star (tensorVec w z i) * M i j * (tensorVec x y j - tensorVec w z j)‖ := norm_add_le _ _
    _ = ‖tensorVec x y i - tensorVec w z i‖ * ‖M i j‖ * ‖tensorVec x y j‖ +
        ‖tensorVec w z i‖ * ‖M i j‖ * ‖tensorVec x y j - tensorVec w z j‖ := by
          simp only [norm_mul, norm_star]
    _ ≤ (2 * κ * ε) * maxEntry M * (κ ^ 2) +
        κ ^ 2 * maxEntry M * (2 * κ * ε) := by
          exact add_le_add
            (mul_le_mul
              (mul_le_mul hi (entry_le M i j) (norm_nonneg _) (by positivity))
              hjx (norm_nonneg _) (mul_nonneg (by positivity) hm))
            (mul_le_mul
              (mul_le_mul hiw (entry_le M i j) (norm_nonneg _) (sq_nonneg κ))
              hj (norm_nonneg _) (mul_nonneg (sq_nonneg κ) hm))
    _ = 4 * maxEntry M * κ ^ 3 * ε := by ring

private lemma quartic_continuity (d : ℕ) (hd : 0 < d) (M : Bip d) (γ κ ε : ℝ)
    (hM : FlatInput M γ) (hε : 0 < ε)
    (w x y z : Vec d) (hw : AmplitudeBound κ w) (hx : AmplitudeBound κ x)
    (hy : AmplitudeBound κ y) (hz : AmplitudeBound κ z)
    (hxw : CloseCoordinates ε x w) (hyz : CloseCoordinates ε y z) :
    |Q M x y - Q M w z| ≤ 4 * γ * κ ^ 3 * ε := by
  have hκ : 0 ≤ κ := amplitude_nonneg hd hx
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd2 : 0 < (d : ℝ) ^ 2 := sq_pos_of_pos hdR
  have hsum : |productValue M x y - productValue M w z| ≤
      (d : ℝ) ^ 4 * (4 * maxEntry M * κ ^ 3 * ε) := by
    unfold productValue
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
    calc
      |(∑ i, ((∑ j, star (tensorVec x y i) * M i j * tensorVec x y j) -
          ∑ j, star (tensorVec w z i) * M i j * tensorVec w z j)).re| ≤
          ‖∑ i, ((∑ j, star (tensorVec x y i) * M i j * tensorVec x y j) -
          ∑ j, star (tensorVec w z i) * M i j * tensorVec w z j)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i, ‖(∑ j, star (tensorVec x y i) * M i j * tensorVec x y j) -
          ∑ j, star (tensorVec w z i) * M i j * tensorVec w z j‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d × Fin d, ∑ j : Fin d × Fin d,
          (4 * maxEntry M * κ ^ 3 * ε) := by
            apply Finset.sum_le_sum
            intro i _
            rw [← Finset.sum_sub_distrib]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
              quadratic_entry_difference M hκ hε.le hx hy hw hz hxw hyz i j)
      _ = (d : ℝ) ^ 4 * (4 * maxEntry M * κ ^ 3 * ε) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
            ring
  have hbound : (d : ℝ)^2 * maxEntry M ≤ γ := hM.2.2.2
  calc
    |Q M x y - Q M w z| = |productValue M x y - productValue M w z| / (d : ℝ)^2 := by
      simp only [Q, ← sub_div, abs_div, abs_of_nonneg hd2.le]
    _ ≤ ((d : ℝ)^4 * (4 * maxEntry M * κ^3 * ε)) / (d : ℝ)^2 :=
      div_le_div_of_nonneg_right hsum hd2.le
    _ = 4 * ((d : ℝ)^2 * maxEntry M) * κ^3 * ε := by field_simp [ne_of_gt hdR] <;> ring
    _ ≤ 4 * γ * κ^3 * ε := by gcongr

private lemma norm_squared_difference {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    {a b : ℂ} (ha : ‖a‖ ≤ κ) (hb : ‖b‖ ≤ κ) (hab : ‖a-b‖ ≤ ε) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * κ * ε := by
  have hdiff : |‖a‖ - ‖b‖| ≤ ε := (abs_norm_sub_norm_le a b).trans hab
  calc
    |‖a‖ ^ 2 - ‖b‖ ^ 2| = |(‖a‖ - ‖b‖) * (‖a‖ + ‖b‖)| := by congr 1; ring
    _ = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ ε * (κ + κ) :=
      mul_le_mul hdiff (add_le_add ha hb) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hε
    _ = 2 * κ * ε := by ring

private lemma normalized_square_bounds {d : ℕ} (hd : 0 < d) {κ : ℝ}
    (hκ : 0 ≤ κ) {x : Vec d} (hx : AmplitudeBound κ x) :
    0 ≤ vecSq x / (d : ℝ) ∧ vecSq x / (d : ℝ) ≤ κ ^ 2 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hnonneg : 0 ≤ vecSq x := Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖)
  have hbound : vecSq x ≤ (d : ℝ) * κ ^ 2 := by
    calc
      vecSq x ≤ ∑ _i : Fin d, κ ^ 2 :=
        Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) hκ).2 (hx i))
      _ = (d : ℝ) * κ ^ 2 := by simp
  refine ⟨div_nonneg hnonneg hdR.le, (div_le_iff₀ hdR).2 ?_⟩
  simpa only [mul_comm] using hbound

private lemma normalized_square_difference {d : ℕ} (hd : 0 < d) {κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) {x w : Vec d}
    (hx : AmplitudeBound κ x) (hw : AmplitudeBound κ w)
    (hxw : CloseCoordinates ε x w) :
    |vecSq x / (d : ℝ) - vecSq w / (d : ℝ)| ≤ 2 * κ * ε := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hbound : |vecSq x - vecSq w| ≤ (d : ℝ) * (2 * κ * ε) := by
    unfold vecSq
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ i : Fin d, (‖x i‖ ^ 2 - ‖w i‖ ^ 2)| ≤
          ∑ i : Fin d, |‖x i‖ ^ 2 - ‖w i‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (2 * κ * ε) :=
        Finset.sum_le_sum fun i _ => norm_squared_difference hκ hε (hx i) (hw i) (hxw i)
      _ = (d : ℝ) * (2 * κ * ε) := by simp
  rw [← sub_div, abs_div, abs_of_pos hdR]
  exact (div_le_iff₀ hdR).2 (by simpa only [mul_comm] using hbound)

private lemma one_penalty_difference {d : ℕ} (hd : 0 < d) {κ ε lam : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hlam : 0 ≤ lam) {x w : Vec d}
    (hx : AmplitudeBound κ x) (hw : AmplitudeBound κ w)
    (hxw : CloseCoordinates ε x w) :
    |lam * ((vecSq x / (d : ℝ) - 1)^2 - (vecSq w / (d : ℝ) - 1)^2)| ≤
      4 * lam * κ * (κ^2 + 1) * ε := by
  obtain ⟨ha0, ha1⟩ := normalized_square_bounds hd hκ hx
  obtain ⟨hb0, hb1⟩ := normalized_square_bounds hd hκ hw
  have hab := normalized_square_difference hd hκ hε hx hw hxw
  have hax : |vecSq x / (d : ℝ) - 1| ≤ κ^2 + 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg κ]
  have hbw : |vecSq w / (d : ℝ) - 1| ≤ κ^2 + 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg κ]
  have hpoly : (vecSq x / (d : ℝ) - 1)^2 - (vecSq w / (d : ℝ) - 1)^2 =
      (vecSq x / (d : ℝ) - vecSq w / (d : ℝ)) *
        ((vecSq x / (d : ℝ) - 1) + (vecSq w / (d : ℝ) - 1)) := by ring
  rw [hpoly, abs_mul, abs_of_nonneg hlam, abs_mul]
  calc
    lam * (|vecSq x / (d : ℝ) - vecSq w / (d : ℝ)| *
      |(vecSq x / (d : ℝ) - 1) + (vecSq w / (d : ℝ) - 1)|) ≤
      lam * (|vecSq x / (d : ℝ) - vecSq w / (d : ℝ)| *
        (|vecSq x / (d : ℝ) - 1| + |vecSq w / (d : ℝ) - 1|)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)) hlam
    _ ≤ lam * ((2 * κ * ε) * (2 * (κ^2 + 1))) := by
      apply mul_le_mul_of_nonneg_left _ hlam
      exact mul_le_mul hab (by linarith)
        (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    _ = 4 * lam * κ * (κ^2 + 1) * ε := by ring

theorem solution (d : ℕ) (hd : 0 < d) (M : Bip d) (γ κ ε lam : ℝ)
    (hM : FlatInput M γ) (hε : 0 < ε) (hlam : 0 < lam)
    (w x y z : Vec d) (hw : AmplitudeBound κ w) (hx : AmplitudeBound κ x)
    (hy : AmplitudeBound κ y) (hz : AmplitudeBound κ z)
    (hxw : CloseCoordinates ε x w) (hyz : CloseCoordinates ε y z) :
    |penalty M lam x y - penalty M lam w z| ≤ 4*γ*κ^3*ε + 8*lam*κ*(κ^2+1)*ε := by
  have hκ : 0 ≤ κ := amplitude_nonneg hd hx
  have hQ := quartic_continuity d hd M γ κ ε hM hε w x y z hw hx hy hz hxw hyz
  have hpx := one_penalty_difference hd hκ hε.le hlam.le hx hw hxw
  have hpy := one_penalty_difference hd hκ hε.le hlam.le hy hz hyz
  have heq : penalty M lam x y - penalty M lam w z =
      (Q M x y - Q M w z) -
        lam * ((vecSq x / (d : ℝ) - 1)^2 - (vecSq w / (d : ℝ) - 1)^2) -
        lam * ((vecSq y / (d : ℝ) - 1)^2 - (vecSq z / (d : ℝ) - 1)^2) := by
    unfold penalty
    ring
  rw [heq]
  have htriangle (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
    calc
      |a - b - c| = |(a + -b) + -c| := rfl
      _ ≤ |a + -b| + |-c| := abs_add_le _ _
      _ ≤ (|a| + |-b|) + |-c| := add_le_add (abs_add_le a (-b)) (le_refl |(-c)|)
      _ = |a| + |b| + |c| := by rw [abs_neg, abs_neg]
  exact (htriangle _ _ _).trans (by linarith)
