-- Prove2me | solution 1 for KhintchineTwoRegime.lemma_5_from_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T12:42:08.732439+00:00
-- url     : https://prove2.me/submissions/f47544e6-4997-4b36-a189-38378ec13b32

import Mathlib
import Definitions.hex_30.hex_f6.Def_KhintchineTwoRegime_K
import Definitions.hex_d1.hex_05.Def_KhintchineTwoRegime_IsProper
import Definitions.hex_9e.hex_9b.Def_KhintchineTwoRegime_pad
import Definitions.hex_d6.hex_11.Def_KhintchineTwoRegime_Phi

set_option autoImplicit false

namespace SzarekWork
open KhintchineTwoRegime

/-- signed sum for a sign vector -/
noncomputable def X {n : ℕ} (a : Fin n → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ i, (if ε i then (1 : ℝ) else -1) * a i

/-- flip the sign at coordinate `k` -/
def flip {n : ℕ} (k : Fin n) (ε : Fin n → Bool) : Fin n → Bool :=
  Function.update ε k (!ε k)

lemma flip_invol {n : ℕ} (k : Fin n) : Function.Involutive (flip k) := by
  intro ε; ext j; by_cases h : j = k
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

lemma X_sub_flip {n : ℕ} (a : Fin n → ℝ) (k : Fin n) (ε : Fin n → Bool) :
    X a ε - X a (flip k ε) = (if ε k then 2 else -2) * a k := by
  unfold X
  rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  rw [Finset.sum_eq_zero (fun j hj => by
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    simp [flip, Function.update_of_ne hjk])]
  cases h : ε k <;> simp [flip, h] <;> ring

/-- Case 1 of Szarek: the first moment dominates every coefficient. -/
theorem K_ge_coeff {n : ℕ} (a : Fin n → ℝ) (k : Fin n) : |a k| ≤ K n a := by
  unfold K
  have hsum : ∑ ε : Fin n → Bool, |X a ε| = ∑ ε : Fin n → Bool, |X a (flip k ε)| :=
    (Equiv.sum_comp ((flip_invol k).toPerm _) (fun ε => |X a ε|)).symm
  have key : ∀ ε, 2 * |a k| ≤ |X a ε| + |X a (flip k ε)| := by
    intro ε
    have := X_sub_flip a k ε
    have h2 : |X a ε - X a (flip k ε)| = 2 * |a k| := by
      rw [this, abs_mul]; cases ε k <;> norm_num
    rw [← h2]; exact abs_sub _ _
  have : (2 : ℝ) ^ n * (2 * |a k|) ≤ 2 * ∑ ε : Fin n → Bool, |X a ε| := by
    calc (2 : ℝ) ^ n * (2 * |a k|) = ∑ _ε : Fin n → Bool, 2 * |a k| := by
          simp [Finset.card_univ, Fintype.card_bool]
      _ ≤ ∑ ε : Fin n → Bool, (|X a ε| + |X a (flip k ε)|) := Finset.sum_le_sum fun ε _ => key ε
      _ = 2 * ∑ ε : Fin n → Bool, |X a ε| := by rw [Finset.sum_add_distrib, ← hsum]; ring
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  show |a k| ≤ (2 ^ n)⁻¹ * ∑ ε : Fin n → Bool, |X a ε|
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  linarith



lemma hasDerivAt_abs_cube (x : ℝ) : HasDerivAt (fun x : ℝ => |x| ^ 3) (3 * |x| * x) x := by
  have h := hasDerivAt_abs_rpow x (p := 3) (by norm_num)
  have e : (fun x : ℝ => |x| ^ (3 : ℝ)) = fun x => |x| ^ 3 := by
    funext y; exact_mod_cast Real.rpow_natCast |y| 3
  rw [e] at h
  convert h using 1
  norm_num

/-- `g w = |Y+w|(Y+w) - |Y-w|(Y-w)` in closed form -/
lemma g_closed (Y w : ℝ) (hw : 0 ≤ w) :
    |Y + w| * (Y + w) - |Y - w| * (Y - w) =
      if w ≤ |Y| then 4 * |Y| * w else 2 * (Y ^ 2 + w ^ 2) := by
  rcases le_total 0 Y with hY | hY
  · rw [abs_of_nonneg hY]
    split_ifs with h
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonpos hY]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring

/-- the function `H_Y(t) = |Y + √t|³ + |Y - √t|³` -/
noncomputable def H (Y t : ℝ) : ℝ := |Y + √t| ^ 3 + |Y - √t| ^ 3

noncomputable def dH (Y t : ℝ) : ℝ :=
  (3 * |Y + √t| * (Y + √t) - 3 * |Y - √t| * (Y - √t)) * (1 / (2 * √t))

lemma hasDerivAt_H (Y t : ℝ) (ht : 0 < t) : HasDerivAt (H Y) (dH Y t) t := by
  have hs : HasDerivAt (fun t : ℝ => √t) (1 / (2 * √t)) t := Real.hasDerivAt_sqrt ht.ne'
  have h1 := (hasDerivAt_abs_cube (Y + √t)).comp t (hs.const_add Y)
  have h2 := (hasDerivAt_abs_cube (Y - √t)).comp t (hs.const_sub Y)
  have := h1.add h2
  show HasDerivAt (fun t => |Y + √t| ^ 3 + |Y - √t| ^ 3) _ t
  convert this using 1 <;> first | rfl | (simp only [dH]; ring)

lemma dH_eq (Y t : ℝ) (ht : 0 < t) :
    dH Y t = if √t ≤ |Y| then 6 * |Y| else 3 * (Y ^ 2 + t) / √t := by
  have hw : 0 < √t := Real.sqrt_pos.mpr ht
  have hg := g_closed Y (√t) hw.le
  unfold dH
  have : (3 * |Y + √t| * (Y + √t) - 3 * |Y - √t| * (Y - √t)) =
      3 * (|Y + √t| * (Y + √t) - |Y - √t| * (Y - √t)) := by ring
  rw [this, hg, Real.sq_sqrt ht.le]
  split_ifs
  · field_simp; ring
  · field_simp

lemma dH_mono (Y : ℝ) : MonotoneOn (dH Y) (Set.Ioi 0) := by
  intro t1 ht1 t2 ht2 h12
  simp only [Set.mem_Ioi] at ht1 ht2
  rw [dH_eq Y t1 ht1, dH_eq Y t2 ht2]
  have w1 : 0 < √t1 := Real.sqrt_pos.mpr ht1
  have w2 : 0 < √t2 := Real.sqrt_pos.mpr ht2
  have hw12 : √t1 ≤ √t2 := Real.sqrt_le_sqrt h12
  have e1 : t1 = √t1 ^ 2 := (Real.sq_sqrt ht1.le).symm
  have e2 : t2 = √t2 ^ 2 := (Real.sq_sqrt ht2.le).symm
  have hY := abs_nonneg Y
  have hY2 : Y ^ 2 = |Y| ^ 2 := (sq_abs Y).symm
  split_ifs with a b b
  · exact le_rfl
  · -- √t1 ≤ |Y| < √t2
    rw [le_div_iff₀ w2, hY2]
    nlinarith [sq_nonneg (√t2 - |Y|), e2]
  · exact absurd (le_trans hw12 b) a
  · rw [div_le_div_iff₀ w1 w2, hY2]
    push Not at a b
    have hab : |Y| * |Y| ≤ √t1 * √t2 := mul_le_mul a.le b.le hY w1.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hw12) (sub_nonneg.mpr hab), e1, e2]

lemma H_cont (Y : ℝ) : Continuous (H Y) := by unfold H; fun_prop

lemma H_convex (Y : ℝ) : ConvexOn ℝ (Set.Ici 0) (H Y) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) (H_cont Y).continuousOn ?_ ?_
  · rw [interior_Ici]; intro t ht; exact (hasDerivAt_H Y t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t1 ht1 t2 ht2 h12
    rw [(hasDerivAt_H Y t1 ht1).deriv, (hasDerivAt_H Y t2 ht2).deriv]
    exact dH_mono Y ht1 ht2 h12

/-- spreading inequality -/
lemma H_spread (Y s r r' : ℝ) (h0 : 0 ≤ r') (h1 : r' ≤ r) (h2 : 2 * r ≤ s) :
    H Y (s - 2 * r') + H Y (s + 2 * r') ≤ H Y (s - 2 * r) + H Y (s + 2 * r) := by
  rcases (le_trans h0 h1).eq_or_lt with hr | hr
  · have : r' = 0 := le_antisymm (hr ▸ h1) h0
    subst this; rw [← hr]
  · set l := (r + r') / (2 * r)
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have ha : (0 : ℝ) ≤ s - 2 * r := by linarith
    have hb : (0 : ℝ) ≤ s + 2 * r := by linarith
    have c := (H_convex Y).2
    have e1 : s + 2 * r' = l • (s + 2 * r) + (1 - l) • (s - 2 * r) := by
      simp only [smul_eq_mul, l]; field_simp; ring
    have e2 : s - 2 * r' = (1 - l) • (s + 2 * r) + l • (s - 2 * r) := by
      simp only [smul_eq_mul, l]; field_simp; ring
    have i1 := c (a := l) (b := 1 - l) (Set.mem_Ici.mpr hb) (Set.mem_Ici.mpr ha) hl0 (by linarith) (by ring)
    have i2 := c (a := 1 - l) (b := l) (Set.mem_Ici.mpr hb) (Set.mem_Ici.mpr ha) (by linarith) hl0 (by ring)
    rw [← e1] at i1; rw [← e2] at i2
    simp only [smul_eq_mul] at i1 i2
    linarith


/-! ## The cubic moment and the spread lemma -/

noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]

lemma abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

/-- signed square-root sum -/
noncomputable def S {n : ℕ} (x : Fin n → ℝ) (ε : Fin n → Bool) : ℝ := ∑ i, sg (ε i) * √(x i)

/-- unnormalised cubic moment -/
noncomputable def F3 {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ ε : Fin n → Bool, |S x ε| ^ 3

lemma flip_self {n : ℕ} (k : Fin n) (ε : Fin n → Bool) : flip k ε k = !ε k := by simp [flip]

lemma flip_ne {n : ℕ} {k j : Fin n} (h : j ≠ k) (ε : Fin n → Bool) : flip k ε j = ε j := by
  simp [flip, Function.update_of_ne h]

lemma S_flip {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (ε : Fin n → Bool) :
    S x (flip k ε) = S x ε - 2 * (sg (ε k) * √(x k)) := by
  unfold S
  have : ∑ i, sg (flip k ε i) * √(x i) - ∑ i, sg (ε i) * √(x i) =
      -2 * (sg (ε k) * √(x k)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single k]
    · rw [flip_self]; cases ε k <;> simp [sg] <;> ring
    · intro j hj; rw [flip_ne hj]; ring
  linarith

/-- the four-flip average -/
lemma sum_four {n : ℕ} {i j : Fin n} (_hij : i ≠ j) (G : (Fin n → Bool) → ℝ) :
    4 * ∑ ε, G ε = ∑ ε, (G ε + G (flip i ε) + G (flip j ε) + G (flip i (flip j ε))) := by
  have h1 : ∑ ε, G (flip i ε) = ∑ ε, G ε := Equiv.sum_comp ((flip_invol i).toPerm _) G
  have h2 : ∑ ε, G (flip j ε) = ∑ ε, G ε := Equiv.sum_comp ((flip_invol j).toPerm _) G
  have h3 : ∑ ε, G (flip i (flip j ε)) = ∑ ε, G ε := by
    exact (Equiv.sum_comp ((flip_invol j).toPerm _) (fun ε => G (flip i ε))).trans h1
  simp only [Finset.sum_add_distrib, h1, h2, h3]; ring

lemma H_sq (Y w : ℝ) : |Y + w| ^ 3 + |Y - w| ^ 3 = H Y (w ^ 2) := by
  unfold H; rw [Real.sqrt_sq_eq_abs]
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]
  · rw [abs_of_nonpos hw]; ring_nf

/-- the four values at the two coordinates -/
lemma quad_eq {n : ℕ} (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k) {i j : Fin n} (hij : i ≠ j)
    (ε : Fin n → Bool) :
    |S x ε| ^ 3 + |S x (flip i ε)| ^ 3 + |S x (flip j ε)| ^ 3 + |S x (flip i (flip j ε))| ^ 3 =
      H (S x ε - sg (ε i) * √(x i) - sg (ε j) * √(x j))
          (x i + x j + 2 * (sg (ε i) * √(x i)) * (sg (ε j) * √(x j))) +
      H (S x ε - sg (ε i) * √(x i) - sg (ε j) * √(x j))
          (x i + x j - 2 * (sg (ε i) * √(x i)) * (sg (ε j) * √(x j))) := by
  set A := sg (ε i) * √(x i)
  set B := sg (ε j) * √(x j)
  set Z := S x ε - A - B
  have e1 : S x (flip i ε) = Z - A + B := by rw [S_flip]; simp only [Z]; ring
  have e2 : S x (flip j ε) = Z + A - B := by rw [S_flip]; simp only [Z]; ring
  have e3 : S x (flip i (flip j ε)) = Z - A - B := by
    rw [S_flip, flip_ne hij, e2]; simp only [A]; ring
  have e0 : S x ε = Z + A + B := by simp only [Z]; ring
  have hA : A ^ 2 = x i := by
    simp only [A]; rw [mul_pow, sg_sq, Real.sq_sqrt (hx i), one_mul]
  have hB : B ^ 2 = x j := by
    simp only [B]; rw [mul_pow, sg_sq, Real.sq_sqrt (hx j), one_mul]
  have q1 : x i + x j + 2 * A * B = (A + B) ^ 2 := by rw [← hA, ← hB]; ring
  have q2 : x i + x j - 2 * A * B = (A - B) ^ 2 := by rw [← hA, ← hB]; ring
  rw [q1, q2, ← H_sq, ← H_sq, e0, e1, e2, e3]
  have r1 : Z + A + B = Z + (A + B) := by ring
  have r2 : Z - A + B = Z - (A - B) := by ring
  have r3 : Z + A - B = Z + (A - B) := by ring
  have r4 : Z - A - B = Z - (A + B) := by ring
  rw [r1, r2, r3, r4]; ring


lemma H_sym (Z s c : ℝ) : H Z (s + 2 * c) + H Z (s - 2 * c) = H Z (s - 2 * |c|) + H Z (s + 2 * |c|) := by
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_nonpos h]; ring_nf

lemma two_sqrt_mul_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * (√a * √b) ≤ a + b := by
  nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- **Spread lemma**: making two coordinates more unequal (same sum, smaller product) lowers
the cubic moment. -/
theorem F3_spread {n : ℕ} {x x' : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (hx' : ∀ k, 0 ≤ x' k)
    {i j : Fin n} (hij : i ≠ j) (hoff : ∀ k, k ≠ i → k ≠ j → x' k = x k)
    (hsum : x' i + x' j = x i + x j) (hprod : x' i * x' j ≤ x i * x j) : F3 x' ≤ F3 x := by
  suffices h : 4 * F3 x' ≤ 4 * F3 x by linarith
  unfold F3
  rw [sum_four hij, sum_four hij]
  refine Finset.sum_le_sum fun ε _ => ?_
  rw [quad_eq x' hx' hij, quad_eq x hx hij]
  have hZ : S x' ε - sg (ε i) * √(x' i) - sg (ε j) * √(x' j) =
      S x ε - sg (ε i) * √(x i) - sg (ε j) * √(x j) := by
    have : S x' ε - S x ε = sg (ε i) * (√(x' i) - √(x i)) + sg (ε j) * (√(x' j) - √(x j)) := by
      unfold S
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add i j hij]
      · ring
      · rintro k ⟨hki, hkj⟩; rw [hoff k hki hkj]; ring
    linarith
  rw [hZ, hsum]
  set Z := S x ε - sg (ε i) * √(x i) - sg (ε j) * √(x j)
  have hc : |sg (ε i) * √(x i) * (sg (ε j) * √(x j))| = √(x i) * √(x j) := by
    rw [abs_mul, abs_mul, abs_mul, abs_sg, abs_sg, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]; ring
  have hc' : |sg (ε i) * √(x' i) * (sg (ε j) * √(x' j))| = √(x' i) * √(x' j) := by
    rw [abs_mul, abs_mul, abs_mul, abs_sg, abs_sg, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]; ring
  have e1 : (2 : ℝ) * (sg (ε i) * √(x i)) * (sg (ε j) * √(x j)) =
      2 * (sg (ε i) * √(x i) * (sg (ε j) * √(x j))) := by ring
  have e2 : (2 : ℝ) * (sg (ε i) * √(x' i)) * (sg (ε j) * √(x' j)) =
      2 * (sg (ε i) * √(x' i) * (sg (ε j) * √(x' j))) := by ring
  rw [e1, e2, H_sym, H_sym, hc, hc']
  refine H_spread Z _ _ _ (by positivity) ?_ (two_sqrt_mul_le _ _ (hx i) (hx j))
  rw [← Real.sqrt_mul (hx' i), ← Real.sqrt_mul (hx i)]
  exact Real.sqrt_le_sqrt hprod


lemma H_zero_zero : H 0 0 = 0 := by simp [H]

lemma H_zero_two : H 0 2 = 4 * √2 := by
  unfold H
  have h : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  rw [zero_add, zero_sub, abs_neg, abs_of_nonneg h]
  have : √2 ^ 3 = 2 * √2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [this]; ring

lemma card_cube (n : ℕ) : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
  simp [Finset.card_univ, Fintype.card_bool]

/-- the extreme configuration: two coordinates equal to `1/2`, the rest zero -/
theorem F3_two_halves {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (hi : x i = 1 / 2) (hj : x j = 1 / 2) (h0 : ∀ k, k ≠ i → k ≠ j → x k = 0) :
    F3 x = 2 ^ n * √2 := by
  have hx : ∀ k, 0 ≤ x k := by
    intro k
    by_cases a : k = i
    · rw [a, hi]; norm_num
    by_cases b : k = j
    · rw [b, hj]; norm_num
    rw [h0 k a b]
  suffices h : 4 * F3 x = 4 * (2 ^ n * √2) by linarith
  unfold F3
  rw [sum_four hij]
  have each : ∀ ε : Fin n → Bool, |S x ε| ^ 3 + |S x (flip i ε)| ^ 3 + |S x (flip j ε)| ^ 3 +
      |S x (flip i (flip j ε))| ^ 3 = 4 * √2 := by
    intro ε
    rw [quad_eq x hx hij]
    have hZ : S x ε - sg (ε i) * √(x i) - sg (ε j) * √(x j) = 0 := by
      unfold S
      rw [Fintype.sum_eq_add i j hij]
      · ring
      · rintro k ⟨a, b⟩; rw [h0 k a b]; simp
    have e : (2 : ℝ) * (sg (ε i) * √(x i)) * (sg (ε j) * √(x j)) =
        2 * (sg (ε i) * √(x i) * (sg (ε j) * √(x j))) := by ring
    rw [hZ, e, H_sym]
    have hc : |sg (ε i) * √(x i) * (sg (ε j) * √(x j))| = 1 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_sg, abs_sg, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _), hi, hj, one_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [hc, hi, hj]
    norm_num
    rw [H_zero_zero, H_zero_two]; ring
  rw [Finset.sum_congr rfl (fun ε _ => each ε), Finset.sum_const, card_cube, nsmul_eq_mul]
  push_cast; ring


/-- coordinates strictly between `0` and `1/2` -/
noncomputable def fracSet {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => 0 < x k ∧ x k < 1 / 2)

/-- sum of a vector whose coordinates off `E` are `0` or `1/2` -/
lemma sum_halves {n : ℕ} (x : Fin n → ℝ) (E : Finset (Fin n))
    (h : ∀ k ∉ E, x k = 0 ∨ x k = 1 / 2) :
    ∑ k, x k = ∑ k ∈ E, x k +
      ((Finset.univ.filter (fun k => k ∉ E ∧ x k = 1 / 2)).card : ℝ) / 2 := by
  rw [← Finset.sum_add_sum_compl E]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ Eᶜ)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkE : k ∉ E := Finset.mem_compl.mp hk
    rcases h k hkE with h0 | h1
    · rw [if_neg (by rintro ⟨_, h⟩; rw [h0] at h; norm_num at h), h0]
    · rw [if_pos ⟨hkE, h1⟩, h1]; norm_num
  · intro k _ hk
    have : k ∈ E := by simpa using hk
    rw [if_neg (fun h => h.1 this)]

lemma not_frac {n : ℕ} {x : Fin n → ℝ} (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 1 / 2) (k : Fin n)
    (hk : k ∉ fracSet x) : x k = 0 ∨ x k = 1 / 2 := by
  simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hk
  rcases hk with a | b
  · left; linarith [h0 k]
  · right; linarith [h1 k]

/-- one spreading step between two fractional coordinates -/
lemma spread_step {n : ℕ} {x : Fin n → ℝ} (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 1 / 2)
    {i j : Fin n} (hij : i ≠ j) (hi : i ∈ fracSet x) (hj : j ∈ fracSet x) (hle : x j ≤ x i) :
    ∃ x' : Fin n → ℝ, (∀ k, 0 ≤ x' k) ∧ (∀ k, x' k ≤ 1 / 2) ∧ ∑ k, x' k = ∑ k, x k ∧
      fracSet x' ⊂ fracSet x ∧ F3 x' ≤ F3 x := by
  simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  set d := min (1 / 2 - x i) (x j)
  have hd0 : 0 ≤ d := le_min (by linarith) (by linarith)
  have hd1 : d ≤ 1 / 2 - x i := min_le_left _ _
  have hd2 : d ≤ x j := min_le_right _ _
  set x' : Fin n → ℝ := fun k => x k + (if k = i then d else 0) - (if k = j then d else 0)
  have xi : x' i = x i + d := by simp [x', hij]
  have xj : x' j = x j - d := by simp [x', Ne.symm hij]
  have xk : ∀ k, k ≠ i → k ≠ j → x' k = x k := by intro k a b; simp [x', a, b]
  have hx'0 : ∀ k, 0 ≤ x' k := by
    intro k
    by_cases a : k = i
    · subst a; rw [xi]; linarith [h0 k]
    by_cases b : k = j
    · subst b; rw [xj]; linarith
    rw [xk k a b]; exact h0 k
  have hx'1 : ∀ k, x' k ≤ 1 / 2 := by
    intro k
    by_cases a : k = i
    · subst a; rw [xi]; linarith
    by_cases b : k = j
    · subst b; rw [xj]; linarith [h1 k]
    rw [xk k a b]; exact h1 k
  refine ⟨x', hx'0, hx'1, ?_, ?_, ?_⟩
  · simp only [x', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  · rw [Finset.ssubset_iff_of_subset]
    · -- the coordinate that hit an endpoint left
      rcases min_choice (1 / 2 - x i) (x j) with e | e
      · refine ⟨i, by simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi, ?_⟩
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
        intro _; rw [xi]; change x i + min (1 / 2 - x i) (x j) ≥ 1 / 2 at *; rw [e]; linarith
      · refine ⟨j, by simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj, ?_⟩
        simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
        intro h; rw [xj] at h; change 0 < x j - min (1 / 2 - x i) (x j) at h; rw [e] at h
        linarith
    · intro k hk
      simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases a : k = i
      · subst a; exact hi
      by_cases b : k = j
      · subst b; exact hj
      rw [xk k a b] at hk; exact hk
  · refine F3_spread h0 hx'0 hij xk (by rw [xi, xj]; ring) ?_
    rw [xi, xj]; nlinarith

/-- **Lower bound at the extreme point**: if `0 ≤ xₖ ≤ 1/2` and `∑ xₖ = 1`, then
`F3 x ≥ 2ⁿ √2`. -/
theorem F3_lower {n : ℕ} : ∀ (m : ℕ) (x : Fin n → ℝ), (fracSet x).card = m →
    (∀ k, 0 ≤ x k) → (∀ k, x k ≤ 1 / 2) → ∑ k, x k = 1 → 2 ^ n * √2 ≤ F3 x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hm h0 h1 hs
  rcases (fracSet x).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · -- every coordinate is 0 or 1/2: exactly two halves
    have hnf : ∀ k, x k = 0 ∨ x k = 1 / 2 := fun k => not_frac h0 h1 k (by simp [he])
    have hsum := sum_halves x ∅ (fun k _ => hnf k)
    simp only [Finset.sum_empty, zero_add, Finset.notMem_empty, not_false_eq_true,
      true_and] at hsum
    rw [hs] at hsum
    have hc : (Finset.univ.filter (fun k => x k = 1 / 2)).card = 2 := by
      have : ((Finset.univ.filter (fun k => x k = 1 / 2)).card : ℝ) = 2 := by linarith
      exact_mod_cast this
    obtain ⟨i, j, hij, hT⟩ := Finset.card_eq_two.mp hc
    have hiT : i ∈ Finset.univ.filter (fun k => x k = 1 / 2) := by rw [hT]; simp
    have hjT : j ∈ Finset.univ.filter (fun k => x k = 1 / 2) := by rw [hT]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiT hjT
    refine le_of_eq (F3_two_halves x hij hiT hjT fun k a b => ?_).symm
    rcases hnf k with h | h
    · exact h
    · have : k ∈ Finset.univ.filter (fun k => x k = 1 / 2) := by simp [h]
      rw [hT] at this; simp at this; tauto
  · -- find a second fractional coordinate
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ fracSet x, j ≠ i := by
      by_contra hcon
      push Not at hcon
      have hnf : ∀ k ∉ ({i} : Finset (Fin n)), x k = 0 ∨ x k = 1 / 2 := by
        intro k hk
        refine not_frac h0 h1 k fun hk' => ?_
        exact hk (by simp [hcon k hk'])
      have hsum := sum_halves x {i} hnf
      rw [hs, Finset.sum_singleton] at hsum
      simp only [fracSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      set N := (Finset.univ.filter (fun k => k ∉ ({i} : Finset (Fin n)) ∧ x k = 1 / 2)).card
      have a : (1 : ℝ) < N := by linarith [hi.2]
      have b : (N : ℝ) < 2 := by linarith [hi.1]
      have a' : 1 < N := by exact_mod_cast a
      have b' : N < 2 := by exact_mod_cast b
      omega
    rcases le_total (x j) (x i) with hle | hle
    · obtain ⟨x', p0, p1, ps, pss, pF⟩ := spread_step h0 h1 (Ne.symm hji) hi hj hle
      exact le_trans (ih _ (hm ▸ Finset.card_lt_card pss) x' rfl p0 p1 (ps.trans hs)) pF
    · obtain ⟨x', p0, p1, ps, pss, pF⟩ := spread_step h0 h1 hji hj hi hle
      exact le_trans (ih _ (hm ▸ Finset.card_lt_card pss) x' rfl p0 p1 (ps.trans hs)) pF


/-! ## Lemma 1: `∑|S| ≥ F3/2` -/

lemma sum_cons {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ ε, f ε = ∑ b : Bool, ∑ ε : Fin n → Bool, f (Fin.cons b ε) := by
  rw [← Fintype.sum_prod_type (fun p : Bool × (Fin n → Bool) => f (Fin.cons p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ (fun p => rfl)).symm

lemma S_cons {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (b : Bool) (ε : Fin n → Bool) :
    S (Fin.cons t x : Fin (n + 1) → ℝ) (Fin.cons b ε) = sg b * √t + S x ε := by
  unfold S; rw [Fin.sum_univ_succ]; simp

/-- (a) appending a coordinate -/
lemma F3_cons {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    F3 (Fin.cons t x : Fin (n + 1) → ℝ) = ∑ ε : Fin n → Bool, H (S x ε) t := by
  unfold F3; rw [sum_cons, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [S_cons, S_cons]; unfold H; simp only [sg]; norm_num; ring_nf

/-- (b) upper bound for `H` -/
lemma H_upper (Y t : ℝ) (ht : 0 ≤ t) : H Y t ≤ 2 * |Y| ^ 3 + 6 * |Y| * t + 2 * (t * √t) := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ t = w ^ 2 := ⟨√t, Real.sqrt_nonneg t, (Real.sq_sqrt ht).symm⟩
  have hsw : √(w ^ 2) = w := Real.sqrt_sq hw
  have key : H Y (w ^ 2) = |(|Y|) + w| ^ 3 + |(|Y|) - w| ^ 3 := by
    unfold H; rw [hsw]
    rcases le_total 0 Y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, add_comm]
      rw [show -Y + w = -(Y - w) by ring, show -Y - w = -(Y + w) by ring, abs_neg, abs_neg]
  rw [key, hsw]
  set y := |Y|
  have hy : 0 ≤ y := abs_nonneg Y
  rw [abs_of_nonneg (by positivity : 0 ≤ y + w)]
  rcases le_total w y with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ y - w)]
    nlinarith [pow_nonneg hw 3]
  · rw [abs_of_nonpos (by linarith : y - w ≤ 0)]
    nlinarith [mul_nonneg hy (sq_nonneg (y - 3 / 2 * w)), mul_nonneg hy (sq_nonneg w),
      pow_nonneg hw 3]

/-- (c) a zero coordinate doubles the cubic moment -/
lemma F3_cons_zero {n : ℕ} (x : Fin n → ℝ) :
    F3 (Fin.cons 0 x : Fin (n + 1) → ℝ) = 2 * F3 x := by
  rw [F3_cons, F3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp [H]; ring

/-- (d) scaling -/
lemma F3_smul {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    F3 (fun k => c * x k) = √c ^ 3 * F3 x := by
  unfold F3; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have : S (fun k => c * x k) ε = √c * S x ε := by
    unfold S; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.sqrt_mul hc]; ring
  rw [this, abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg c)]


/-- partial sums `∑_{i<k} xᵢ` -/
noncomputable def P {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i, if i.val < k then x i else 0

lemma P_zero {n : ℕ} (x : Fin n → ℝ) : P x 0 = 0 := by simp [P]

lemma P_n {n : ℕ} (x : Fin n → ℝ) : P x n = ∑ i, x i := by simp [P]

lemma P_succ {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (hk : k < n) : P x (k + 1) = P x k + x ⟨k, hk⟩ := by
  unfold P
  rw [show x ⟨k, hk⟩ = ∑ i, (if i = ⟨k, hk⟩ then x i else 0) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = ⟨k, hk⟩
  · subst h; simp
  · have : i.val ≠ k := fun e => h (Fin.ext e)
    rw [if_neg h]
    by_cases h2 : i.val < k
    · rw [if_pos (by omega), if_pos h2]; ring
    · rw [if_neg (by omega), if_neg h2]; ring

lemma P_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (k : ℕ) : 0 ≤ P x k :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hx i]

lemma P_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (k : ℕ) : P x k ≤ ∑ i, x i :=
  Finset.sum_le_sum fun i _ => by split_ifs <;> simp [hx i]

/-- the chain of spread vectors -/
noncomputable def chain {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (k : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cons (t * (1 - P x k)) (fun i => if i.val < k then (1 + t) * x i else x i)

lemma chain_step {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (hs : ∑ i, x i = 1) {t : ℝ}
    (ht : 0 ≤ t) (htx : ∀ k, 0 < x k → t ≤ x k) (k : ℕ) (hk : k < n) :
    F3 (chain x t (k + 1)) ≤ F3 (chain x t k) := by
  have hP := P_le hx k
  have hP0 := P_nonneg hx k
  have nn : ∀ m, ∀ i, 0 ≤ chain x t m i := by
    intro m i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [chain, Fin.cons_zero]
      exact mul_nonneg ht (by linarith [P_le hx m])
    · simp only [chain, Fin.cons_succ]; split_ifs
      · exact mul_nonneg (by linarith) (hx i)
      · exact hx i
  set a := x ⟨k, hk⟩
  have hsk1 : chain x t (k + 1) (Fin.succ ⟨k, hk⟩) = (1 + t) * a := by
    simp only [chain, Fin.cons_succ, a]; rw [if_pos (by simp)]
  have hsk0 : chain x t k (Fin.succ ⟨k, hk⟩) = a := by
    simp only [chain, Fin.cons_succ, a]; rw [if_neg (by simp)]
  have h01 : chain x t (k + 1) 0 = t * (1 - P x k) - t * a := by
    simp only [chain, Fin.cons_zero, P_succ x k hk]; ring
  have h00 : chain x t k 0 = t * (1 - P x k) := by simp [chain]
  refine F3_spread (nn k) (nn (k + 1)) (Fin.succ_ne_zero (⟨k, hk⟩ : Fin n)) ?_ ?_ ?_
  · intro m hm1 hm0
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hm0
    subst hi
    have hik : i.val ≠ k := fun e => hm1 (by congr 1; exact Fin.ext e)
    simp only [chain, Fin.cons_succ]
    by_cases h : i.val < k
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · rw [hsk1, hsk0, h01, h00]; ring
  · rw [hsk1, hsk0, h01, h00]
    have ha : 0 ≤ a := hx _
    rcases ha.eq_or_lt with h | h
    · rw [← h]; simp
    · have h2 : t ≤ a := htx _ h
      have : t * (1 - P x k) ≤ a := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg ht ha) (sub_nonneg.mpr this),
        mul_nonneg (mul_nonneg ht ht) (mul_nonneg ha ha)]

lemma chain_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (hs : ∑ i, x i = 1) {t : ℝ}
    (ht : 0 ≤ t) (htx : ∀ k, 0 < x k → t ≤ x k) :
    ∀ k, k ≤ n → F3 (chain x t k) ≤ F3 (chain x t 0) := by
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih => intro hk; exact le_trans (chain_step hx hs ht htx k hk) (ih (by omega))

lemma chain_zero {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    chain x t 0 = (Fin.cons t x : Fin (n + 1) → ℝ) := by
  simp [chain, P_zero]

lemma chain_n {n : ℕ} (x : Fin n → ℝ) (hs : ∑ i, x i = 1) (t : ℝ) :
    chain x t n = (Fin.cons 0 (fun i => (1 + t) * x i) : Fin (n + 1) → ℝ) := by
  simp [chain, P_n, hs]

lemma cube_sqrt_ge (t : ℝ) (ht : 0 ≤ t) : 1 + 3 / 2 * t ≤ √(1 + t) ^ 3 := by
  set s := √(1 + t)
  have hs2 : s ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [mul_nonneg (sq_nonneg (s - 1)) (by linarith : (0 : ℝ) ≤ 2 * s + 1)]

lemma F3_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ F3 x :=
  Finset.sum_nonneg fun ε _ => by positivity

/-- the estimate for a fixed small `t` -/
lemma lemma1_t {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (hs : ∑ i, x i = 1) {t : ℝ}
    (ht : 0 < t) (htx : ∀ k, 0 < x k → t ≤ x k) :
    F3 x ≤ 2 * ∑ ε, |S x ε| + 2 * 2 ^ n / 3 * √t := by
  have c := chain_le hx hs ht.le htx n le_rfl
  rw [chain_n x hs, chain_zero, F3_cons_zero, F3_smul x _ (by linarith), F3_cons] at c
  have up : ∑ ε : Fin n → Bool, H (S x ε) t ≤
      ∑ ε : Fin n → Bool, (2 * |S x ε| ^ 3 + 6 * |S x ε| * t + 2 * (t * √t)) :=
    Finset.sum_le_sum fun ε _ => H_upper _ t ht.le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, card_cube, nsmul_eq_mul] at up
  have g := cube_sqrt_ge t ht.le
  have hF := F3_nonneg x
  unfold F3 at hF c
  set F := ∑ ε : Fin n → Bool, |S x ε| ^ 3
  set E := ∑ ε : Fin n → Bool, |S x ε|
  have h1 : 2 * ((1 + 3 / 2 * t) * F) ≤ 2 * (√(1 + t) ^ 3 * F) := by gcongr
  have h3 : 3 * t * F ≤ 6 * t * E + 2 ^ n * 2 * (t * √t) := by push_cast at up; nlinarith
  have h4 : t * (3 * F) ≤ t * (6 * E + 2 * 2 ^ n * √t) := by nlinarith
  have := le_of_mul_le_mul_left h4 ht
  unfold F3; linarith

/-- **Lemma 1**: `∑|S| ≥ F3/2` -/
theorem lemma1 {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (hs : ∑ i, x i = 1) :
    F3 x ≤ 2 * ∑ ε, |S x ε| := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hs
    · exact h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set g : Fin n → ℝ := fun k => if 0 < x k then x k else 1
  obtain ⟨k0, hk0⟩ := exists_eq_ciInf_of_finite (f := g)
  have hg : 0 < ⨅ k, g k := by
    rw [← hk0]; simp only [g]; split_ifs with h; exacts [h, one_pos]
  have hgx : ∀ k, 0 < x k → (⨅ k, g k) ≤ x k := by
    intro k hk; have := ciInf_le (Finite.bddBelow_range g) k; simp only [g, if_pos hk] at this
    exact this
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set c := 3 * δ / (2 * 2 ^ n)
  have hc : 0 < c := by positivity
  set t := min (⨅ k, g k) (c ^ 2)
  have ht : 0 < t := lt_min hg (by positivity)
  have htx : ∀ k, 0 < x k → t ≤ x k := fun k hk => le_trans (min_le_left _ _) (hgx k hk)
  have hst : √t ≤ c := by
    rw [show c = √(c ^ 2) by rw [Real.sqrt_sq hc.le]]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  have := lemma1_t hx hs ht htx
  have e : 2 * 2 ^ n / 3 * c = δ := by simp only [c]; field_simp
  have : 2 * 2 ^ n / 3 * √t ≤ δ := by rw [← e]; gcongr
  linarith


/-! ## Szarek's inequality in the `K` form -/

/-- sign-normalising involution: flip the coordinates where `a` is negative -/
noncomputable def negFlip {n : ℕ} (a : Fin n → ℝ) (ε : Fin n → Bool) : Fin n → Bool :=
  fun i => if a i < 0 then !ε i else ε i

lemma negFlip_invol {n : ℕ} (a : Fin n → ℝ) : Function.Involutive (negFlip a) := by
  intro ε; funext i; simp only [negFlip]; split_ifs <;> simp

lemma X_negFlip {n : ℕ} (a : Fin n → ℝ) (ε : Fin n → Bool) :
    X a (negFlip a ε) = S (fun i => a i ^ 2) ε := by
  unfold X S
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sqrt_sq_eq_abs]
  simp only [negFlip, sg]
  split_ifs with h1 h2 h3 h4 <;> simp_all [abs_of_neg, abs_of_nonneg]

lemma sum_absX {n : ℕ} (a : Fin n → ℝ) :
    ∑ ε, |X a ε| = ∑ ε, |S (fun i => a i ^ 2) ε| := by
  rw [← Equiv.sum_comp ((negFlip_invol a).toPerm _) (fun ε => |X a ε|)]
  exact Finset.sum_congr rfl fun ε _ => by rw [Function.Involutive.coe_toPerm, X_negFlip]

lemma K_eq {n : ℕ} (a : Fin n → ℝ) : K n a = (2 ^ n)⁻¹ * ∑ ε, |S (fun i => a i ^ 2) ε| := by
  rw [← sum_absX]; rfl

/-- **Szarek's inequality**, normalised -/
theorem szarek_unit {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) : 1 / √2 ≤ K n a := by
  by_cases hbig : ∃ k, 1 / 2 ≤ a k ^ 2
  · -- Case 1
    obtain ⟨k, hk⟩ := hbig
    refine le_trans ?_ (K_ge_coeff a k)
    rw [← Real.sqrt_sq_eq_abs, div_le_iff₀ (by positivity), ← Real.sqrt_mul (sq_nonneg _)]
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  · -- Case 2
    push Not at hbig
    set x : Fin n → ℝ := fun i => a i ^ 2
    have hx : ∀ k, 0 ≤ x k := fun k => sq_nonneg _
    have hl := F3_lower _ x rfl hx (fun k => (hbig k).le) ha
    have h1 := lemma1 hx ha
    rw [K_eq]
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs : 0 < √2 := by positivity
    rw [div_le_iff₀ hs, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ h2]
    nlinarith

/-- **Szarek's inequality**, homogeneous form: `K n a ≥ ‖a‖₂ / √2` -/
theorem szarek {n : ℕ} (a : Fin n → ℝ) : √(∑ i, a i ^ 2) / √2 ≤ K n a := by
  have hsum0 : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsum : ∑ i, a i ^ 2 = √(∑ i, a i ^ 2) ^ 2 := (Real.sq_sqrt hsum0).symm
  generalize hr : √(∑ i, a i ^ 2) = r at hsum ⊢
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  rcases hr0.eq_or_lt with h | h
  · rw [← h, zero_div]
    unfold K; positivity
  · have hu := szarek_unit (fun i => a i / r) (by
      simp only [div_pow]; rw [← Finset.sum_div, hsum, div_self (by positivity)])
    have hK : K n (fun i => a i / r) = K n a / r := by
      unfold K
      have e : ∀ ε : Fin n → Bool, |∑ i, (if ε i then (1 : ℝ) else -1) * (a i / r)| =
          |∑ i, (if ε i then (1 : ℝ) else -1) * a i| / r := by
        intro ε
        rw [show ∑ i, (if ε i then (1 : ℝ) else -1) * (a i / r) =
            (∑ i, (if ε i then (1 : ℝ) else -1) * a i) / r by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring,
          abs_div, abs_of_pos h]
      simp only [e, ← Finset.sum_div]; ring
    rw [hK, le_div_iff₀ h] at hu
    rw [div_le_iff₀ (by positivity)]
    calc r = (1 / √2 * r) * √2 := by field_simp
      _ ≤ K n a * √2 := by gcongr


/-! ## The head-two averaging bound -/

lemma X_flip {n : ℕ} (a : Fin n → ℝ) (k : Fin n) (ε : Fin n → Bool) :
    X a (flip k ε) = X a ε - 2 * (sg (ε k) * a k) := by
  have := X_sub_flip a k ε
  have e : (if ε k then (2 : ℝ) else -2) * a k = 2 * (sg (ε k) * a k) := by
    cases ε k <;> simp [sg]
  linarith

lemma G_ge (Y u : ℝ) : 2 * |u| ≤ |Y + u| + |Y - u| := by
  have := abs_sub (Y + u) (Y - u)
  rw [show Y + u - (Y - u) = 2 * u by ring, abs_mul, abs_two] at this
  linarith

lemma sg_eq_of {u v : Bool} (h : u = v) : sg v = sg u := by rw [h]
lemma sg_neg_of {u v : Bool} (h : u ≠ v) : sg v = -sg u := by
  cases u <;> cases v <;> simp_all [sg]

lemma four_bound (Y s t a b : ℝ) (hs : |s| = 1) (ht : t = s ∨ t = -s) (hq : 0 ≤ a + b) :
    2 * (a + b) + (|Y + s * (a - b)| + |Y + s * (a - b) - 2 * (s * (a - b))|) ≤
      |Y + s * a + t * b| + |Y + s * a + t * b - 2 * (s * a)| + |Y + s * a + t * b - 2 * (t * b)| +
        |Y + s * a + t * b - 2 * (t * b) - 2 * (s * a)| := by
  have g := G_ge Y (s * (a + b))
  rw [abs_mul, hs, one_mul, abs_of_nonneg hq] at g
  rcases ht with h | h <;> rw [h]
  · have e1 : Y + s * a + s * b = Y + s * (a + b) := by ring
    have e2 : Y + s * a + s * b - 2 * (s * a) = Y + s * (a - b) - 2 * (s * (a - b)) := by ring
    have e3 : Y + s * a + s * b - 2 * (s * b) = Y + s * (a - b) := by ring
    have e4 : Y + s * a + s * b - 2 * (s * b) - 2 * (s * a) = Y - s * (a + b) := by ring
    rw [e4, e2, e3, e1]; linarith
  · have e1 : Y + s * a + -s * b = Y + s * (a - b) := by ring
    have e2 : Y + s * a + -s * b - 2 * (s * a) = Y - s * (a + b) := by ring
    have e3 : Y + s * a + -s * b - 2 * (-s * b) = Y + s * (a + b) := by ring
    have e4 : Y + s * a + -s * b - 2 * (-s * b) - 2 * (s * a) =
        Y + s * (a - b) - 2 * (s * (a - b)) := by ring
    rw [e4, e2, e3, e1]; linarith

lemma sg_cases (u v : Bool) : sg v = sg u ∨ sg v = -sg u := by
  cases u <;> cases v <;> simp [sg]

theorem head_two {n : ℕ} (hn : 2 ≤ n) (ω : Fin n → ℝ) (hnn : ∀ i, 0 ≤ ω i) :
    (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩) / 2 +
      √((ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩) ^ 2 +
        ∑ i : Fin n, if 2 ≤ i.val then ω i ^ 2 else 0) / (2 * √2) ≤ K n ω := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set a := ω i0 with ha
  set b := ω i1 with hb
  have hq : 0 ≤ a + b := add_nonneg (hnn i0) (hnn i1)
  set ω' : Fin n → ℝ := fun i => if i = i0 then a - b else if i = i1 then 0 else ω i
  have w0 : ω' i0 = a - b := by simp [ω']
  have w1 : ω' i1 = 0 := by simp [ω', Ne.symm h01]
  have wk : ∀ k, k ≠ i0 → k ≠ i1 → ω' k = ω k := by intro k h1 h2; simp [ω', h1, h2]
  have hY : ∀ ε, X ω' ε - sg (ε i0) * (a - b) = X ω ε - sg (ε i0) * a - sg (ε i1) * b := by
    intro ε
    have : X ω' ε - X ω ε = sg (ε i0) * ((a - b) - a) + sg (ε i1) * (0 - b) := by
      unfold X
      rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add i0 i1 h01]
      · rw [w0, w1]; simp only [sg]; ring
      · rintro k ⟨hk0, hk1⟩; rw [wk k hk0 hk1]; ring
    linarith
  -- pointwise four-flip bound
  have per : ∀ ε, 2 * (a + b) + (|X ω' ε| + |X ω' (flip i0 ε)|) ≤
      |X ω ε| + |X ω (flip i0 ε)| + |X ω (flip i1 ε)| + |X ω (flip i0 (flip i1 ε))| := by
    intro ε
    rw [X_flip ω' i0, X_flip ω i0, X_flip ω i1, X_flip ω i0, X_flip ω i1, flip_ne h01, w0]
    obtain ⟨Y, hY1, hY2⟩ : ∃ Y, X ω ε = Y + sg (ε i0) * a + sg (ε i1) * b ∧
        X ω' ε = Y + sg (ε i0) * (a - b) :=
      ⟨X ω ε - sg (ε i0) * a - sg (ε i1) * b, by ring, by linarith [hY ε]⟩
    rw [hY1, hY2]
    exact four_bound Y _ _ a b (abs_sg _) (sg_cases (ε i0) (ε i1)) hq
  -- sum the pointwise bound
  have hflip0 : ∑ ε, |X ω' (flip i0 ε)| = ∑ ε, |X ω' ε| :=
    Equiv.sum_comp ((flip_invol i0).toPerm _) (fun ε => |X ω' ε|)
  have hsum : 2 * (a + b) * 2 ^ n + 2 * ∑ ε, |X ω' ε| ≤ 4 * ∑ ε, |X ω ε| := by
    rw [sum_four h01 (fun ε => |X ω ε|)]
    calc 2 * (a + b) * 2 ^ n + 2 * ∑ ε, |X ω' ε|
        = ∑ ε : Fin n → Bool, (2 * (a + b) + (|X ω' ε| + |X ω' (flip i0 ε)|)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hflip0, Finset.sum_const, card_cube,
            nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := Finset.sum_le_sum fun ε _ => per ε
  -- Szarek for ω'
  have hsz := szarek ω'
  have hsq : ∑ i, ω' i ^ 2 = (a - b) ^ 2 + ∑ i : Fin n, if 2 ≤ i.val then ω i ^ 2 else 0 := by
    rw [show (a - b) ^ 2 = ∑ i : Fin n, if i = i0 then (a - b) ^ 2 else 0 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : i = i0
    · subst h0; rw [w0]; simp [i0]
    by_cases h1 : i = i1
    · subst h1; rw [w1, if_neg (Ne.symm h01)]; simp [i1]
    · rw [wk i h0 h1, if_neg h0, zero_add]
      have : 2 ≤ i.val := by
        have a0 : i.val ≠ 0 := fun e => h0 (Fin.ext e)
        have a1 : i.val ≠ 1 := fun e => h1 (Fin.ext e)
        omega
      rw [if_pos this]
  rw [hsq] at hsz
  have hKω : K n ω = (2 ^ n)⁻¹ * ∑ ε, |X ω ε| := rfl
  have hKω' : K n ω' = (2 ^ n)⁻¹ * ∑ ε, |X ω' ε| := rfl
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have key : (a + b) / 2 + K n ω' / 2 ≤ K n ω := by
    rw [hKω, hKω']
    rw [show (a + b) / 2 + ((2 ^ n)⁻¹ * ∑ ε, |X ω' ε|) / 2 =
        (2 ^ n)⁻¹ * (2 * (a + b) * 2 ^ n + 2 * ∑ ε, |X ω' ε|) / 4 by field_simp; ring]
    rw [div_le_iff₀ (by norm_num)]
    calc (2 ^ n)⁻¹ * (2 * (a + b) * 2 ^ n + 2 * ∑ ε, |X ω' ε|)
        ≤ (2 ^ n)⁻¹ * (4 * ∑ ε, |X ω ε|) := by gcongr
      _ = ((2 ^ n)⁻¹ * ∑ ε, |X ω ε|) * 4 := by ring
  have : √((a - b) ^ 2 + ∑ i : Fin n, if 2 ≤ i.val then ω i ^ 2 else 0) / (2 * √2) ≤
      K n ω' / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < √2)).mp hsz
    nlinarith
  linarith



lemma G_ge'' (Y u : ℝ) : 2 * |u| ≤ |Y + u| + |Y - u| := by
  have := abs_sub (Y + u) (Y - u)
  rw [show Y + u - (Y - u) = 2 * u by ring, abs_mul, abs_two] at this
  linarith

/-- the sixteen sign patterns of four nonnegative numbers around a common shift `Y` -/
lemma core16 (Y a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    6 * (a + b + c + d) +
      (|Y + (a + b - c - d)| + |Y - (a + b - c - d)|) +
      (|Y + (a - b + c - d)| + |Y - (a - b + c - d)|) +
      (|Y + (a - b - c + d)| + |Y - (a - b - c + d)|) ≤
    (|Y + (a + b + c + d)| + |Y - (a + b + c + d)|) +
      (|Y + (a + b + c - d)| + |Y - (a + b + c - d)|) +
      (|Y + (a + b - c + d)| + |Y - (a + b - c + d)|) +
      (|Y + (a - b + c + d)| + |Y - (a - b + c + d)|) +
      (|Y + (-a + b + c + d)| + |Y - (-a + b + c + d)|) +
      (|Y + (a + b - c - d)| + |Y - (a + b - c - d)|) +
      (|Y + (a - b + c - d)| + |Y - (a - b + c - d)|) +
      (|Y + (a - b - c + d)| + |Y - (a - b - c + d)|) := by
  have g0 := G_ge'' Y (a + b + c + d)
  have g1 := G_ge'' Y (a + b + c - d)
  have g2 := G_ge'' Y (a + b - c + d)
  have g3 := G_ge'' Y (a - b + c + d)
  have g4 := G_ge'' Y (-a + b + c + d)
  rw [abs_of_nonneg (by linarith : 0 ≤ a + b + c + d)] at g0
  have t1 := le_abs_self (a + b + c - d)
  have t2 := le_abs_self (a + b - c + d)
  have t3 := le_abs_self (a - b + c + d)
  have t4 := le_abs_self (-a + b + c + d)
  linarith


/-! ## Lemma 5 of Fang–Wang -/

section Four
variable {m : ℕ}

/-- split a sum over `Fin (m+4)` into the first four coordinates and the tail -/
lemma sum_split4 (f : Fin (m + 4) → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      ∑ i, (if 4 ≤ i.val then f i else 0) := by
  have h : ∀ i, f i = (if i.val < 4 then f i else 0) + (if 4 ≤ i.val then f i else 0) := by
    intro i; by_cases h : i.val < 4
    · rw [if_pos h, if_neg (by omega)]; ring
    · rw [if_neg h, if_pos (by omega)]; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, ← Finset.sum_filter]
  have hs : Finset.univ.filter (fun i : Fin (m + 4) => i.val < 4) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hs, Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
  ring


/-- tail signed sum -/
noncomputable def R (ω : Fin (m + 4) → ℝ) (ε : Fin (m + 4) → Bool) : ℝ :=
  ∑ i, if 4 ≤ i.val then sg (ε i) * ω i else 0

/-- the padded vector `(c, 0, 0, 0, ω₅, …)` -/
noncomputable def pc (ω : Fin (m + 4) → ℝ) (c : ℝ) : Fin (m + 4) → ℝ :=
  fun i => if i.val = 0 then c else if i.val < 4 then 0 else ω i

lemma X_split (ω : Fin (m + 4) → ℝ) (ε : Fin (m + 4) → Bool) :
    X ω ε = sg (ε ⟨0, by omega⟩) * ω ⟨0, by omega⟩ + sg (ε ⟨1, by omega⟩) * ω ⟨1, by omega⟩ +
      sg (ε ⟨2, by omega⟩) * ω ⟨2, by omega⟩ + sg (ε ⟨3, by omega⟩) * ω ⟨3, by omega⟩ + R ω ε := by
  exact sum_split4 (fun i => sg (ε i) * ω i)

lemma X_pc (ω : Fin (m + 4) → ℝ) (c : ℝ) (ε : Fin (m + 4) → Bool) :
    X (pc ω c) ε = sg (ε ⟨0, by omega⟩) * c + R ω ε := by
  rw [show X (pc ω c) ε = ∑ i, sg (ε i) * pc ω c i from rfl, sum_split4]
  simp only [pc]; norm_num
  unfold R
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> first | rfl | omega | (simp_all [Fin.ext_iff]; try omega)

lemma R_flip (ω : Fin (m + 4) → ℝ) (k : Fin (m + 4)) (hk : k.val < 4) (ε : Fin (m + 4) → Bool) :
    R ω (flip k ε) = R ω ε := by
  unfold R
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [flip_ne (fun e => by rw [e] at h; omega)]
  · rfl

lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

lemma sg_pm (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

lemma sumsq_pc (ω : Fin (m + 4) → ℝ) (c : ℝ) :
    ∑ i, pc ω c i ^ 2 = c ^ 2 + ∑ i, (if 4 ≤ i.val then ω i ^ 2 else 0) := by
  rw [sum_split4]; simp only [pc]; norm_num
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> first | rfl | omega | (simp_all [Fin.ext_iff]; try omega)


/-- the 16-flip sum at `ε` -/
noncomputable def G16 (ω : Fin (m + 4) → ℝ) (ε : Fin (m + 4) → Bool) : ℝ :=
  let i0 : Fin (m + 4) := ⟨0, by omega⟩
  let i1 : Fin (m + 4) := ⟨1, by omega⟩
  let i2 : Fin (m + 4) := ⟨2, by omega⟩
  let i3 : Fin (m + 4) := ⟨3, by omega⟩
  let G' := fun e => |X ω e| + |X ω (flip i0 e)| + |X ω (flip i1 e)| + |X ω (flip i0 (flip i1 e))|
  G' ε + G' (flip i2 ε) + G' (flip i3 ε) + G' (flip i2 (flip i3 ε))

set_option maxHeartbeats 1000000 in
lemma point16 (ω : Fin (m + 4) → ℝ) (hnn : ∀ i, 0 ≤ ω i) (ε : Fin (m + 4) → Bool) :
    6 * (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩ + ω ⟨2, by omega⟩ + ω ⟨3, by omega⟩) +
      (|X (pc ω (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩)) ε| +
        |X (pc ω (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩))
          (flip ⟨0, by omega⟩ ε)|) +
      (|X (pc ω (ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩ + ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩)) ε| +
        |X (pc ω (ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩ + ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩))
          (flip ⟨0, by omega⟩ ε)|) +
      (|X (pc ω (ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ + ω ⟨3, by omega⟩)) ε| +
        |X (pc ω (ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ + ω ⟨3, by omega⟩))
          (flip ⟨0, by omega⟩ ε)|) ≤ G16 ω ε := by
  have n10 : (⟨1, by omega⟩ : Fin (m + 4)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have n20 : (⟨2, by omega⟩ : Fin (m + 4)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have n30 : (⟨3, by omega⟩ : Fin (m + 4)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have n01 : (⟨0, by omega⟩ : Fin (m + 4)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have n21 : (⟨2, by omega⟩ : Fin (m + 4)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have n31 : (⟨3, by omega⟩ : Fin (m + 4)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have n02 : (⟨0, by omega⟩ : Fin (m + 4)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have n12 : (⟨1, by omega⟩ : Fin (m + 4)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have n32 : (⟨3, by omega⟩ : Fin (m + 4)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have n03 : (⟨0, by omega⟩ : Fin (m + 4)) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
  have n13 : (⟨1, by omega⟩ : Fin (m + 4)) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
  have n23 : (⟨2, by omega⟩ : Fin (m + 4)) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
  simp only [X_pc]
  simp only [G16, X_split, flip_self, flip_ne n10, flip_ne n20, flip_ne n30, flip_ne n01,
    flip_ne n21, flip_ne n31, flip_ne n02, flip_ne n12, flip_ne n32, flip_ne n03, flip_ne n13,
    flip_ne n23, R_flip ω (⟨0, by omega⟩ : Fin (m + 4)) (by norm_num),
    R_flip ω (⟨1, by omega⟩ : Fin (m + 4)) (by norm_num),
    R_flip ω (⟨2, by omega⟩ : Fin (m + 4)) (by norm_num),
    R_flip ω (⟨3, by omega⟩ : Fin (m + 4)) (by norm_num), sg_not]
  have core := core16 (R ω ε) (ω ⟨0, by omega⟩) (ω ⟨1, by omega⟩) (ω ⟨2, by omega⟩)
    (ω ⟨3, by omega⟩) (hnn _) (hnn _) (hnn _) (hnn _)
  rcases sg_pm (ε ⟨0, by omega⟩) with h0 | h0 <;> rcases sg_pm (ε ⟨1, by omega⟩) with h1 | h1 <;>
    rcases sg_pm (ε ⟨2, by omega⟩) with h2 | h2 <;> rcases sg_pm (ε ⟨3, by omega⟩) with h3 | h3 <;>
    rw [h0, h1, h2, h3] <;> ring_nf at core ⊢ <;> linarith


lemma sum16 (ω : Fin (m + 4) → ℝ) : 16 * ∑ ε, |X ω ε| = ∑ ε, G16 ω ε := by
  have h01 : (⟨0, by omega⟩ : Fin (m + 4)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h23 : (⟨2, by omega⟩ : Fin (m + 4)) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
  have hA := sum_four h01 (fun e => |X ω e|)
  have hB := sum_four h23 (fun e => |X ω e| + |X ω (flip ⟨0, by omega⟩ e)| +
    |X ω (flip ⟨1, by omega⟩ e)| + |X ω (flip ⟨0, by omega⟩ (flip ⟨1, by omega⟩ e))|)
  simp only at hA hB
  unfold G16
  rw [← hB, ← hA]; ring

lemma sum_pc (ω : Fin (m + 4) → ℝ) (c : ℝ) :
    ∑ ε, (|X (pc ω c) ε| + |X (pc ω c) (flip ⟨0, by omega⟩ ε)|) = 2 * ∑ ε, |X (pc ω c) ε| := by
  have h := Equiv.sum_comp ((flip_invol (⟨0, by omega⟩ : Fin (m + 4))).toPerm _)
    (fun ε => |X (pc ω c) ε|)
  simp only [Function.Involutive.coe_toPerm] at h
  rw [Finset.sum_add_distrib, h]; ring

/-- **Lemma 4** (four-coordinate decomposition), in `K` form -/
theorem lemma4 (ω : Fin (m + 4) → ℝ) (hnn : ∀ i, 0 ≤ ω i) :
    3 / 8 * (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩ + ω ⟨2, by omega⟩ + ω ⟨3, by omega⟩) +
      (K (m + 4) (pc ω (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩)) +
       K (m + 4) (pc ω (ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩ + ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩)) +
       K (m + 4) (pc ω (ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ + ω ⟨3, by omega⟩)))
        / 8 ≤ K (m + 4) ω := by
  have tot := Finset.sum_le_sum (fun ε (_ : ε ∈ Finset.univ) => point16 ω hnn ε)
  rw [← sum16, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_pc, sum_pc, sum_pc, Finset.sum_const, card_cube, nsmul_eq_mul] at tot
  have hK : ∀ v : Fin (m + 4) → ℝ, K (m + 4) v = (2 ^ (m + 4))⁻¹ * ∑ ε, |X v ε| := fun v => rfl
  rw [hK, hK, hK, hK]
  have h2 : (0 : ℝ) < 2 ^ (m + 4) := by positivity
  push_cast at tot
  rw [← sub_nonneg]
  have : (2 ^ (m + 4) : ℝ)⁻¹ * ∑ ε, |X ω ε| - (3 / 8 * (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩ +
      ω ⟨2, by omega⟩ + ω ⟨3, by omega⟩) + ((2 ^ (m + 4))⁻¹ * ∑ ε, |X (pc ω (ω ⟨0, by omega⟩ +
      ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩)) ε| + (2 ^ (m + 4))⁻¹ * ∑ ε,
      |X (pc ω (ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩ + ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩)) ε| +
      (2 ^ (m + 4))⁻¹ * ∑ ε, |X (pc ω (ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ +
      ω ⟨3, by omega⟩)) ε|) / 8) = (2 ^ (m + 4))⁻¹ / 16 * (16 * ∑ ε, |X ω ε| -
      (6 * (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩ + ω ⟨2, by omega⟩ + ω ⟨3, by omega⟩) * 2 ^ (m + 4) +
      2 * ∑ ε, |X (pc ω (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩)) ε| +
      2 * ∑ ε, |X (pc ω (ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩ + ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩)) ε| +
      2 * ∑ ε, |X (pc ω (ω ⟨0, by omega⟩ - ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ + ω ⟨3, by omega⟩)) ε|))
      := by field_simp; ring
  rw [this]
  apply mul_nonneg (by positivity)
  linarith

end Four

end SzarekWork

open KhintchineTwoRegime in
theorem solution (m : ℕ) (ω : Fin (m + 4) → ℝ)
    (hω : KhintchineTwoRegime.IsProper ω) :
    KhintchineTwoRegime.Phi (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩)
      (ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩ - ω ⟨2, by omega⟩ - ω ⟨3, by omega⟩) ≤
        KhintchineTwoRegime.K (m + 4) ω := by
  obtain ⟨hanti, hnn, hnorm⟩ := hω
  have hL := SzarekWork.lemma4 ω hnn
  -- Szarek on each padded vector
  have sz : ∀ c, √(c ^ 2 + ∑ i, (if 4 ≤ i.val then ω i ^ 2 else 0)) / √2 ≤
      K (m + 4) (SzarekWork.pc ω c) := by
    intro c; have := SzarekWork.szarek (SzarekWork.pc ω c)
    rwa [SzarekWork.sumsq_pc] at this
  -- norm identity
  have hsum : ∑ i, ω i ^ 2 = 1 := by
    have : √(∑ i, ω i ^ 2) = 1 := hnorm
    rwa [Real.sqrt_eq_one] at this
  rw [SzarekWork.sum_split4 (fun i => ω i ^ 2)] at hsum
  -- name the quantities
  set a := ω ⟨0, by omega⟩
  set b := ω ⟨1, by omega⟩
  set c := ω ⟨2, by omega⟩
  set d := ω ⟨3, by omega⟩
  set T := ∑ i : Fin (m + 4), (if 4 ≤ i.val then ω i ^ 2 else 0)
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hab : b ≤ a := hanti (show (⟨0, by omega⟩ : Fin (m + 4)) ≤ ⟨1, by omega⟩ by
    simp [Fin.le_iff_val_le_val])
  have hbc : c ≤ b := hanti (show (⟨1, by omega⟩ : Fin (m + 4)) ≤ ⟨2, by omega⟩ by
    simp [Fin.le_iff_val_le_val])
  have hcd : d ≤ c := hanti (show (⟨2, by omega⟩ : Fin (m + 4)) ≤ ⟨3, by omega⟩ by
    simp [Fin.le_iff_val_le_val])
  have hd0 : 0 ≤ d := hnn _
  set q := a + b
  set x := a + b - c - d
  have s1 := sz x
  have s2 := sz (a - b + c - d)
  have s3 := sz (a - b - c + d)
  -- the radicands
  have hA : Aq q x ≤ x ^ 2 + T := by
    unfold Aq; simp only [q, x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd),
      mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hab),
      mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hcd), sq_nonneg (b - c)]
  have hB : Bq q x ≤ T := by
    unfold Bq; simp only [q, x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd),
      mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hab),
      mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hcd), sq_nonneg (b - c)]
  have r1 : √(Aq q x) ≤ √(x ^ 2 + T) := Real.sqrt_le_sqrt hA
  have r2 : √(Bq q x) ≤ √((a - b + c - d) ^ 2 + T) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b + c - d)])
  have r3 : √(Bq q x) ≤ √((a - b - c + d) ^ 2 + T) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b - c + d)])
  have hs2 : 0 < √2 := by positivity
  unfold Phi
  have e : (√(Aq q x) + 2 * √(Bq q x)) / (8 * √2) ≤
      (√(x ^ 2 + T) / √2 + √((a - b + c - d) ^ 2 + T) / √2 + √((a - b - c + d) ^ 2 + T) / √2) / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (√(x ^ 2 + T) / √2 + √((a - b + c - d) ^ 2 + T) / √2 + √((a - b - c + d) ^ 2 + T) / √2) * (8 * √2)
        = 8 * (√(x ^ 2 + T) + √((a - b + c - d) ^ 2 + T) + √((a - b - c + d) ^ 2 + T)) := by
      field_simp
    rw [this]; nlinarith
  have hq : 3 / 4 * q - 3 / 8 * x = 3 / 8 * (a + b + c + d) := by simp only [q, x]; ring
  rw [hq]
  linarith
