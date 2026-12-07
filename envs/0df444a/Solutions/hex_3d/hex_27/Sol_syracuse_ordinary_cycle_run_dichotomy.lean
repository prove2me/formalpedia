-- Prove2me | solution 1 for syracuse_ordinary_cycle_run_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T20:10:44.365874+00:00
-- url     : https://prove2.me/submissions/5117b9c4-1b40-48d6-a644-a53b74689647

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

open scoped BigOperators

noncomputable section


namespace Brox

/-- The value of a finite cyclic sequence at the natural index `j`. -/
def cyclicAt {r : ℕ} (hr : 0 < r) (f : Fin r → ℝ)
    (j : ℕ) : ℝ :=
  f ⟨j % r, Nat.mod_lt _ hr⟩

/-- The sum of `m` consecutive entries, beginning at `j`. -/
def cyclicSum {r : ℕ} (hr : 0 < r) (f : Fin r → ℝ)
    (j m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, cyclicAt hr f (j + i)

/-- The sum around one complete period. -/
def cycleTotal {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) : ℝ :=
  cyclicSum hr f 0 r

lemma cyclicAt_mod {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j : ℕ) :
    cyclicAt hr f (j % r) = cyclicAt hr f j := by
  unfold cyclicAt
  apply congrArg f
  apply Fin.ext
  simp

lemma cyclicSum_start_mod {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m : ℕ) :
    cyclicSum hr f (j % r) m = cyclicSum hr f j m := by
  simp only [cyclicSum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold cyclicAt
  apply congrArg f
  apply Fin.ext
  simp [Nat.add_mod]

lemma cyclicSum_add {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m n : ℕ) :
    cyclicSum hr f j (m + n) =
      cyclicSum hr f j m + cyclicSum hr f (j + m) n := by
  simpa [cyclicSum, Nat.add_assoc] using
    (Finset.sum_range_add
      (fun i => cyclicAt hr f (j + i)) m n)

lemma cyclicSum_succ {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m : ℕ) :
    cyclicSum hr f j (m + 1) =
      cyclicSum hr f j m + cyclicAt hr f (j + m) := by
  simpa [cyclicSum] using cyclicSum_add hr f j m 1

lemma cyclicSum_period {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m : ℕ) :
    cyclicSum hr f (r + j) m = cyclicSum hr f j m := by
  simp only [cyclicSum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold cyclicAt
  apply congrArg f
  apply Fin.ext
  simp [Nat.add_mod, Nat.add_assoc]

lemma cyclicSum_full {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j : ℕ) :
    cyclicSum hr f j r = cycleTotal hr f := by
  have h₁ := cyclicSum_add hr f 0 j r
  have h₂ := cyclicSum_add hr f 0 r j
  have hp :
      cyclicSum hr f r j = cyclicSum hr f 0 j := by
    simpa using cyclicSum_period hr f 0 j
  rw [Nat.add_comm j r] at h₁
  simp only [zero_add] at h₁ h₂
  rw [hp] at h₂
  unfold cycleTotal
  linarith

lemma cyclicSum_nonneg {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m : ℕ)
    (hf : ∀ i, 0 ≤ f i) :
    0 ≤ cyclicSum hr f j m := by
  unfold cyclicSum
  apply Finset.sum_nonneg
  intro i hi
  exact hf _

lemma cyclicSum_le_total {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m : ℕ) (hm : m ≤ r)
    (hf : ∀ i, 0 ≤ f i) :
    cyclicSum hr f j m ≤ cycleTotal hr f := by
  have hs := cyclicSum_add hr f j m (r - m)
  have hlen : m + (r - m) = r := Nat.add_sub_of_le hm
  rw [hlen, cyclicSum_full hr f j] at hs
  have ht :=
    cyclicSum_nonneg hr f (j + m) (r - m) hf
  linarith

lemma cyclicSum_sub {r : ℕ} (hr : 0 < r)
    (f g : Fin r → ℝ) (j m : ℕ) :
    cyclicSum hr (fun i => f i - g i) j m =
      cyclicSum hr f j m - cyclicSum hr g j m := by
  unfold cyclicSum cyclicAt
  rw [Finset.sum_sub_distrib]

lemma cyclicSum_const_mul {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (c : ℝ) (j m : ℕ) :
    cyclicSum hr (fun i => c * f i) j m =
      c * cyclicSum hr f j m := by
  unfold cyclicSum cyclicAt
  rw [Finset.mul_sum]

lemma cycleTotal_sub {r : ℕ} (hr : 0 < r)
    (f g : Fin r → ℝ) :
    cycleTotal hr (fun i => f i - g i) =
      cycleTotal hr f - cycleTotal hr g := by
  unfold cycleTotal
  exact cyclicSum_sub hr f g 0 r

lemma cycleTotal_const_mul {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (c : ℝ) :
    cycleTotal hr (fun i => c * f i) =
      c * cycleTotal hr f := by
  unfold cycleTotal
  exact cyclicSum_const_mul hr f c 0 r

lemma cycleTotal_pos_of_pos {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (hf : ∀ i, 0 < f i) :
    0 < cycleTotal hr f := by
  have hfirst : 0 < cyclicSum hr f 0 1 := by
    simpa [cyclicSum, cyclicAt] using hf ⟨0, hr⟩
  have htail :
      0 ≤ cyclicSum hr f 1 (r - 1) :=
    cyclicSum_nonneg hr f 1 (r - 1)
      (fun i => (hf i).le)
  have hs := cyclicSum_add hr f 0 1 (r - 1)
  have hlen : 1 + (r - 1) = r := by omega
  rw [hlen] at hs
  change 0 < cyclicSum hr f 0 r
  linarith

/-- A zero-total cyclic sequence has a rotation with nonpositive prefixes. -/
lemma exists_balanced_rotation {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (htotal : cycleTotal hr f = 0) :
    ∃ q : ℕ, q < r ∧
      ∀ m : ℕ, m ≤ r → cyclicSum hr f q m ≤ 0 := by
  let P : ℕ → ℝ := fun m => cyclicSum hr f 0 m
  have hne : (Finset.range r).Nonempty :=
    ⟨0, Finset.mem_range.mpr hr⟩
  obtain ⟨q, hqmem, hqmax⟩ :=
    Finset.exists_max_image (Finset.range r) P hne
  have hq : q < r := Finset.mem_range.mp hqmem
  refine ⟨q, hq, ?_⟩
  intro m hm
  have hend : P (q + m) ≤ P q := by
    by_cases hlt : q + m < r
    · exact hqmax _ (Finset.mem_range.mpr hlt)
    · have hle : r ≤ q + m := Nat.le_of_not_gt hlt
      by_cases heq : q + m = r
      · have hzero :=
          hqmax 0 (Finset.mem_range.mpr hr)
        have hpr : P r = 0 := by
          simpa [P, cycleTotal] using htotal
        calc
          P (q + m) = P r := by rw [heq]
          _ = 0 := hpr
          _ = P 0 := by simp [P, cyclicSum]
          _ ≤ P q := hzero
      · have hgt : r < q + m :=
          lt_of_le_of_ne hle (Ne.symm heq)
        let u : ℕ := q + m - r
        have hu : u < r := by
          dsimp [u]
          omega
        have hdecomp : q + m = r + u := by
          dsimp [u]
          omega
        have humax :=
          hqmax u (Finset.mem_range.mpr hu)
        have hper :
            cyclicSum hr f r u = cyclicSum hr f 0 u := by
          simpa using cyclicSum_period hr f 0 u
        have hsum : P (r + u) = P r + P u := by
          calc
            P (r + u) =
                cyclicSum hr f 0 r +
                  cyclicSum hr f r u := by
              simpa [P] using cyclicSum_add hr f 0 r u
            _ = P r + P u := by
              rw [hper]
        calc
          P (q + m) = P (r + u) := by rw [hdecomp]
          _ = P r + P u := hsum
          _ = P u := by
            have hpr : P r = 0 := by
              simpa [P, cycleTotal] using htotal
            rw [hpr, zero_add]
          _ ≤ P q := humax
  have hadd :
      P (q + m) = P q + cyclicSum hr f q m := by
    simpa [P] using cyclicSum_add hr f 0 q m
  linarith

/-- Brox's geometric linear optimization for a fixed cyclic order. -/
lemma exists_linear_prefix {r : ℕ} (hr : 0 < r)
    (x : Fin r → ℝ) (q : ℕ) (α : ℝ)
    (hα : 0 < α) (hX : 0 < cycleTotal hr x) :
    ∃ j : ℕ, j < r ∧
      -α * cyclicAt hr x (q + j) +
          cyclicSum hr x q j ≤
        -cycleTotal hr x /
          ((1 + 1 / α) ^ r - 1) := by
  let γ : ℝ := 1 / α
  let β : ℝ := 1 + γ
  let X : ℝ := cycleTotal hr x
  let Q : ℝ := X / (β ^ r - 1)
  have hγ : 0 < γ := by
    dsimp [γ]
    positivity
  have hβ : 1 < β := by
    dsimp [β]
    linarith
  have hβ0 : 0 ≤ β := le_of_lt (lt_trans zero_lt_one hβ)
  have hpow : 1 < β ^ r :=
    one_lt_pow₀ hβ (Nat.ne_of_gt hr)
  have hden : 0 < β ^ r - 1 := sub_pos.mpr hpow
  have hX' : 0 < X := by simpa [X] using hX
  have hQ : 0 < Q := by
    dsimp [Q]
    exact div_pos hX' hden
  by_contra hno
  have hfail :
      ∀ j : ℕ, j < r →
        -Q <
          -α * cyclicAt hr x (q + j) +
            cyclicSum hr x q j := by
    intro j hj
    have hnle :
        ¬(-α * cyclicAt hr x (q + j) +
              cyclicSum hr x q j ≤ -Q) := by
      intro hle
      apply hno
      refine ⟨j, hj, ?_⟩
      have hQe : -Q = -cycleTotal hr x / ((1 + 1 / α) ^ r - 1) := by
        simp only [Q, X, β, γ]; ring
      linarith
    exact lt_of_not_ge hnle
  have hstep :
      ∀ j : ℕ, j < r →
        cyclicAt hr x (q + j) <
          γ * (cyclicSum hr x q j + Q) := by
    intro j hj
    have hh := hfail j hj
    have hmul :
        α * cyclicAt hr x (q + j) <
          cyclicSum hr x q j + Q := by
      linarith
    have hdiv :
        cyclicAt hr x (q + j) <
          (cyclicSum hr x q j + Q) / α :=
      (lt_div_iff₀ hα).2 (by
        simpa [mul_comm] using hmul)
    simpa [γ, div_eq_mul_inv, mul_comm] using hdiv
  have hbound :
      ∀ m : ℕ, m ≤ r →
        cyclicSum hr x q m ≤ Q * (β ^ m - 1) := by
    intro m
    induction m with
    | zero =>
        intro hm
        simp [cyclicSum]
    | succ m ih =>
        intro hm
        have hm_lt : m < r := by omega
        have ih' := ih (by omega)
        have hz := hstep m hm_lt
        have hmul :=
          mul_le_mul_of_nonneg_left ih' hβ0
        rw [cyclicSum_succ hr x q m]
        calc
          cyclicSum hr x q m + cyclicAt hr x (q + m) ≤
              cyclicSum hr x q m +
                γ * (cyclicSum hr x q m + Q) :=
            add_le_add le_rfl hz.le
          _ = β * cyclicSum hr x q m + γ * Q := by
            dsimp [β]
            ring
          _ ≤ β * (Q * (β ^ m - 1)) + γ * Q :=
            add_le_add hmul le_rfl
          _ = Q * (β ^ (m + 1) - 1) := by
            rw [pow_succ]
            dsimp [β]
            ring
  let n : ℕ := r - 1
  have hnlt : n < r := by
    dsimp [n]
    omega
  have hn1 : n + 1 = r := by
    dsimp [n]
    omega
  have hb := hbound n (by omega)
  have hz := hstep n hnlt
  have hmul := mul_le_mul_of_nonneg_left hb hβ0
  have hsumr := cyclicSum_succ hr x q n
  rw [hn1] at hsumr
  have hstrict :
      cyclicSum hr x q r < Q * (β ^ r - 1) := by
    rw [hsumr]
    calc
      cyclicSum hr x q n + cyclicAt hr x (q + n) <
          cyclicSum hr x q n +
            γ * (cyclicSum hr x q n + Q) :=
        add_lt_add_of_le_of_lt le_rfl hz
      _ = β * cyclicSum hr x q n + γ * Q := by
        dsimp [β]
        ring
      _ ≤ β * (Q * (β ^ n - 1)) + γ * Q :=
        add_le_add hmul le_rfl
      _ = Q * (β ^ (n + 1) - 1) := by
        rw [pow_succ]
        dsimp [β]
        ring
      _ = Q * (β ^ r - 1) := by rw [hn1]
  have hQmul : Q * (β ^ r - 1) = X := by
    dsimp [Q]
    field_simp [ne_of_gt hden]
  rw [cyclicSum_full hr x q, hQmul] at hstrict
  exact lt_irrefl _ hstrict

/-- The equal-total core of Brox's lemma. -/
lemma brox_equal_total {r : ℕ} (hr : 0 < r)
    (x y : Fin r → ℝ) (α X : ℝ)
    (hα : 0 < α)
    (hy : ∀ i, 0 ≤ y i)
    (hxsum : cycleTotal hr x = X)
    (hysum : cycleTotal hr y = X) (hX : 0 < X) :
    ∃ j : ℕ, j < r ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ r →
        -α * cyclicAt hr x j +
            cyclicSum hr (fun i => y i - x i) j m ≤
          -X / ((1 + 1 / α) ^ r - 1) := by
  let d : Fin r → ℝ := fun i => y i - x i
  have hdtotal : cycleTotal hr d = 0 := by
    calc
      cycleTotal hr d =
          cycleTotal hr y - cycleTotal hr x := by
        exact cycleTotal_sub hr y x
      _ = 0 := by rw [hysum, hxsum]; ring
  obtain ⟨q, hq, hbalanced⟩ :=
    exists_balanced_rotation hr d hdtotal
  have hxpos : 0 < cycleTotal hr x := by
    rw [hxsum]
    exact hX
  obtain ⟨j, hj, hlinear⟩ :=
    exists_linear_prefix hr x q α hα hxpos
  refine ⟨(q + j) % r, Nat.mod_lt _ hr, ?_⟩
  intro m hm1 hm
  have hprefix : cyclicSum hr d q (j + m) ≤ 0 := by
    by_cases hle : j + m ≤ r
    · exact hbalanced (j + m) hle
    · have hgt : r < j + m := Nat.lt_of_not_ge hle
      let u : ℕ := j + m - r
      have hu : u ≤ r := by
        dsimp [u]
        omega
      have hdecomp : j + m = r + u := by
        dsimp [u]
        omega
      have hfull : cyclicSum hr d q r = 0 := by
        rw [cyclicSum_full hr d q, hdtotal]
      have hperiod :
          cyclicSum hr d (q + r) u =
            cyclicSum hr d q u := by
        simpa [Nat.add_comm] using cyclicSum_period hr d q u
      rw [hdecomp]
      calc
        cyclicSum hr d q (r + u) =
            cyclicSum hr d q r +
              cyclicSum hr d (q + r) u :=
          cyclicSum_add hr d q r u
        _ = cyclicSum hr d q u := by
          rw [hfull, hperiod, zero_add]
        _ ≤ 0 := hbalanced u hu
  have hjoin := cyclicSum_add hr d q j m
  have hdj := cyclicSum_sub hr y x q j
  have hyj := cyclicSum_nonneg hr y q j hy
  have hsegment :
      cyclicSum hr d (q + j) m ≤ cyclicSum hr x q j := by
    linarith
  have hlin := hlinear
  rw [hxsum] at hlin
  rw [cyclicAt_mod hr x (q + j)]
  rw [cyclicSum_start_mod hr d (q + j) m]
  linarith

/--
Brox Lemma 5.1 in pointwise form. The selected `j` works for every
partial length `m`, hence also for the finite maximum over `1 ≤ m ≤ r`.
-/
theorem broxCyclicMinimax {r : ℕ} (hr : 0 < r)
    (x y : Fin r → ℝ) (α X Y : ℝ)
    (hα : 0 < α)
    (hy : ∀ i, 0 ≤ y i)
    (hxsum : cycleTotal hr x = X)
    (hysum : cycleTotal hr y = Y)
    (hX : 0 < X) (hY : 0 < Y) :
    ∃ j : ℕ, j < r ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ r →
        -α * cyclicAt hr x j +
            cyclicSum hr (fun i => y i - x i) j m ≤
          max 0 (Y - X) -
            X / ((1 + 1 / α) ^ r - 1) := by
  let yt : Fin r → ℝ := fun i => (X / Y) * y i
  have hratio : 0 ≤ X / Y := (div_pos hX hY).le
  have hyt : ∀ i, 0 ≤ yt i := by
    intro i
    exact mul_nonneg hratio (hy i)
  have hytsum : cycleTotal hr yt = X := by
    calc
      cycleTotal hr yt = (X / Y) * cycleTotal hr y := by
        exact cycleTotal_const_mul hr y (X / Y)
      _ = (X / Y) * Y := by rw [hysum]
      _ = X := by field_simp [ne_of_gt hY]
  obtain ⟨j, hj, hequal⟩ :=
    brox_equal_total hr x yt α X hα hyt
      hxsum hytsum hX
  refine ⟨j, hj, ?_⟩
  intro m hm1 hm
  let T : ℝ := cyclicSum hr y j m
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact cyclicSum_nonneg hr y j m hy
  have hTle : T ≤ Y := by
    have hle := cyclicSum_le_total hr y j m hm hy
    rw [hysum] at hle
    simpa [T] using hle
  have hytm :
      cyclicSum hr yt j m = (X / Y) * T := by
    simpa [yt, T] using
      cyclicSum_const_mul hr y (X / Y) j m
  have hextraEq :
      cyclicSum hr (fun i => y i - yt i) j m =
        ((Y - X) / Y) * T := by
    rw [cyclicSum_sub hr y yt j m, hytm]
    field_simp [ne_of_gt hY]
    ring
  have hextra :
      cyclicSum hr (fun i => y i - yt i) j m ≤
        max 0 (Y - X) := by
    rw [hextraEq]
    by_cases hXY : X ≤ Y
    · have hc : 0 ≤ (Y - X) / Y :=
        div_nonneg (sub_nonneg.mpr hXY) hY.le
      have hmul := mul_le_mul_of_nonneg_left hTle hc
      calc
        ((Y - X) / Y) * T ≤ ((Y - X) / Y) * Y := hmul
        _ = Y - X := by field_simp [ne_of_gt hY]
        _ = max 0 (Y - X) := by
          symm
          exact max_eq_right (sub_nonneg.mpr hXY)
    · have hYX : Y - X ≤ 0 := by linarith
      have hc : (Y - X) / Y ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hYX hY.le
      have hmul : ((Y - X) / Y) * T ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hT0
      rw [max_eq_left hYX]
      exact hmul
  have hdecomp :
      cyclicSum hr (fun i => y i - x i) j m =
        cyclicSum hr (fun i => yt i - x i) j m +
          cyclicSum hr (fun i => y i - yt i) j m := by
    have h₁ := cyclicSum_sub hr y x j m
    have h₂ := cyclicSum_sub hr yt x j m
    have h₃ := cyclicSum_sub hr y yt j m
    linarith
  have hmain := hequal m hm1 hm
  rw [neg_div] at hmain
  rw [hdecomp]
  linarith

/-- The exact specialization used in Q23438 (1.1)--(1.2). -/
theorem broxRunSpecializationAux {r : ℕ} (hr : 0 < r)
    (a b : Fin r → ℝ) (c δ : ℝ)
    (hc : 0 < c) (hδ : δ = 1 + c)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ j : ℕ, j < r ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ r →
        -cyclicAt hr a j +
            cyclicSum hr (fun i => b i - c * a i) j m ≤
          max 0
              (cycleTotal hr (fun i => b i - c * a i)) -
            (c / (δ ^ r - 1)) * cycleTotal hr a := by
  let x : Fin r → ℝ := fun i => c * a i
  let X : ℝ := c * cycleTotal hr a
  let Y : ℝ := cycleTotal hr b
  have hy : ∀ i, 0 ≤ b i := fun i => (hb i).le
  have hxsum : cycleTotal hr x = X := by
    dsimp [x, X]
    exact cycleTotal_const_mul hr a c
  have hysum : cycleTotal hr b = Y := rfl
  have hN : 0 < cycleTotal hr a :=
    cycleTotal_pos_of_pos hr a ha
  have hX : 0 < X := by
    dsimp [X]
    positivity
  have hY : 0 < Y := by
    dsimp [Y]
    exact cycleTotal_pos_of_pos hr b hb
  obtain ⟨j, hj, hall⟩ :=
    broxCyclicMinimax hr x b (1 / c) X Y
      (one_div_pos.mpr hc) hy hxsum hysum hX hY
  refine ⟨j, hj, ?_⟩
  intro m hm1 hm
  have hs := hall m hm1 hm
  have hs' :
      -(1 / c) * (c * cyclicAt hr a j) +
          cyclicSum hr (fun i => b i - c * a i) j m ≤
        max 0 (Y - X) -
          X / ((1 + 1 / (1 / c)) ^ r - 1) := by
    simpa [x, cyclicAt, cyclicSum] using hs
  have hbeta : 1 + 1 / (1 / c) = δ := by
    rw [hδ]
    field_simp [hc.ne']
  have hDelta :
      Y - X =
        cycleTotal hr (fun i => b i - c * a i) := by
    dsimp [X, Y]
    calc
      cycleTotal hr b - c * cycleTotal hr a =
          cycleTotal hr b -
            cycleTotal hr (fun i => c * a i) := by
        rw [cycleTotal_const_mul]
      _ = cycleTotal hr (fun i => b i - c * a i) := by
        symm
        exact cycleTotal_sub hr b (fun i => c * a i)
  have hfirst :
      -(1 / c) * (c * cyclicAt hr a j) =
        -cyclicAt hr a j := by
    field_simp [hc.ne']
  have hquot :
      X / (δ ^ r - 1) =
        (c / (δ ^ r - 1)) * cycleTotal hr a := by
    dsimp [X]
    ring
  rw [hbeta, hDelta, hfirst, hquot] at hs'
  exact hs'

/-- Q23438 (1.2), with `δ = log₂ 3` and `c = δ - 1`. -/
theorem broxRunSpecialization {r : ℕ} (hr : 0 < r)
    (a b : Fin r → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ j : ℕ, j < r ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ r →
        -cyclicAt hr a j +
            cyclicSum hr
              (fun i =>
                b i - (Real.logb 2 3 - 1) * a i) j m ≤
          max 0
              (cycleTotal hr
                (fun i =>
                  b i - (Real.logb 2 3 - 1) * a i)) -
            ((Real.logb 2 3 - 1) /
              ((Real.logb 2 3) ^ r - 1)) *
                cycleTotal hr a := by
  have hlog2 : 0 < Real.log (2 : ℝ) :=
    Real.log_pos (by norm_num)
  have hlog23 :
      Real.log (2 : ℝ) < Real.log (3 : ℝ) := by
    exact Real.strictMonoOn_log
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
  have hdelta : 1 < Real.logb 2 3 := by
    rw [← Real.log_div_log]
    exact (lt_div_iff₀ hlog2).2 (by simpa using hlog23)
  have hc : 0 < Real.logb 2 3 - 1 := sub_pos.mpr hdelta
  simpa using
    broxRunSpecializationAux hr a b
      (Real.logb 2 3 - 1) (Real.logb 2 3) hc
      (by ring) ha hb

/-- One run `1^(a-1), (b+1)` in valuation-word notation. -/
def runWord (a b : ℕ) : List ℕ :=
  List.replicate (a - 1) 1 ++ [b + 1]

/-- Concatenation of the runs in increasing `Fin r` order. -/
def runsWord {r : ℕ} (a b : Fin r → ℕ) : List ℕ :=
  (List.ofFn (fun i => runWord (a i) (b i))).flatten

/-- Exact realization of a positive accelerated `3x+k` word. -/
def RealizesArc (k : ℕ) : ℕ → List ℕ → ℕ → Prop
  | x, [], y => y = x
  | x, e :: es, y =>
      ∃ z : ℕ,
        Odd z ∧
        2 ^ e * z = 3 * x + k ∧
        RealizesArc k z es y

/-- Composition of the row equations gives the published affine identity. -/
theorem realizesArc_affine {k x y : ℕ} {w : List ℕ}
    (h : RealizesArc k x w y) :
    2 ^ w.sum * y =
      3 ^ w.length * x + k * syracuseAffineConstant w := by
  induction w generalizing x with
  | nil =>
      simpa [RealizesArc, syracuseAffineConstant] using h
  | cons e es ih =>
      simp only [RealizesArc] at h
      rcases h with ⟨z, hz, hstep, htail⟩
      have hs := ih htail
      calc
        2 ^ (e :: es).sum * y =
            2 ^ e * (2 ^ es.sum * y) := by
          simp [pow_add, mul_assoc]
        _ = 2 ^ e *
            (3 ^ es.length * z +
              k * syracuseAffineConstant es) := by
          rw [hs]
        _ = 3 ^ es.length * (2 ^ e * z) +
            k * (2 ^ e * syracuseAffineConstant es) := by
          ring
        _ = 3 ^ es.length * (3 * x + k) +
            k * (2 ^ e * syracuseAffineConstant es) := by
          rw [hstep]
        _ = 3 ^ (e :: es).length * x +
            k * syracuseAffineConstant (e :: es) := by
          simp [syracuseAffineConstant, pow_succ]
          ring


end Brox

namespace SyracuseRunAux

/-- Helper: `SyRun k x w` says the valuation word `w` is realized from the odd state `x` by
`x ↦ (3x + k) / 2 ^ a`, with every intermediate state an odd natural number. -/
def SyRun (k : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | x, a :: t => ∃ y : ℕ, Odd y ∧ 2 ^ a * y = 3 * x + k ∧ SyRun k y t

lemma syRun_of_prefix (k : ℕ) : ∀ (w : List ℕ) (x : ℕ),
    (∀ i < w.length, ∃ y : ℕ, Odd y ∧
      2 ^ (w.take (i + 1)).sum * y =
        3 ^ (w.take (i + 1)).length * x + k * syracuseAffineConstant (w.take (i + 1))) →
    SyRun k x w := by
  intro w
  induction w with
  | nil => intro x _; trivial
  | cons a t ih =>
    intro x h
    obtain ⟨y, hyodd, hy⟩ := h 0 (by simp)
    simp [syracuseAffineConstant] at hy
    refine ⟨y, hyodd, by simpa using hy, ?_⟩
    apply ih
    intro i hi
    obtain ⟨z, hzodd, hz⟩ := h (i + 1) (by simpa using hi)
    refine ⟨z, hzodd, ?_⟩
    simp only [List.take_succ_cons, List.sum_cons, List.length_cons, syracuseAffineConstant] at hz
    have e : 2 ^ a * (2 ^ (t.take (i + 1)).sum * z) =
        2 ^ a * (3 ^ (t.take (i + 1)).length * y + k * syracuseAffineConstant (t.take (i + 1))) := by
      calc 2 ^ a * (2 ^ (t.take (i + 1)).sum * z)
          = 2 ^ (a + (t.take (i + 1)).sum) * z := by rw [pow_add]; ring
        _ = 3 ^ ((t.take (i + 1)).length + 1) * x +
            k * (3 ^ (t.take (i + 1)).length + 2 ^ a * syracuseAffineConstant (t.take (i + 1))) := hz
        _ = 3 ^ (t.take (i + 1)).length * (3 * x + k) +
            2 ^ a * (k * syracuseAffineConstant (t.take (i + 1))) := by ring
        _ = 3 ^ (t.take (i + 1)).length * (2 ^ a * y) +
            2 ^ a * (k * syracuseAffineConstant (t.take (i + 1))) := by rw [hy]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) e


lemma syRun_ones (k : ℕ) : ∀ (m x : ℕ) (rest : List ℕ),
    SyRun k x (List.replicate m 1 ++ rest) →
    ∃ y : ℕ, 2 ^ m * (y + k) = 3 ^ m * (x + k) ∧ SyRun k y rest := by
  intro m
  induction m with
  | zero => intro x rest h; exact ⟨x, by simp, by simpa using h⟩
  | succ m ih =>
    intro x rest h
    rw [List.replicate_succ, List.cons_append] at h
    obtain ⟨y1, _, hy1, h1⟩ := h
    obtain ⟨y, hy, hr⟩ := ih y1 rest h1
    refine ⟨y, ?_, hr⟩
    have e : 2 * (y1 + k) = 3 * (x + k) := by simp at hy1; omega
    calc 2 ^ (m + 1) * (y + k) = 2 * (2 ^ m * (y + k)) := by ring
      _ = 2 * (3 ^ m * (y1 + k)) := by rw [hy]
      _ = 3 ^ m * (2 * (y1 + k)) := by ring
      _ = 3 ^ m * (3 * (x + k)) := by rw [e]
      _ = 3 ^ (m + 1) * (x + k) := by ring

/-- Exact valuation at a run entry, with the state after the run. -/
lemma syRun_run_entry (k x m b : ℕ) (t : List ℕ) (hk : Odd k) (hb : 2 ≤ b)
    (h : SyRun k x (List.replicate m 1 ++ b :: t)) :
    ∃ y y' : ℕ, Odd y ∧ 2 ^ m * (y + k) = 3 ^ m * (x + k) ∧
      2 ^ b * y' = 3 * y + k ∧ SyRun k y' t ∧
      2 ^ (m + 1) ∣ x + k ∧ ¬ 2 ^ (m + 2) ∣ x + k := by
  obtain ⟨y, hy, hr⟩ := syRun_ones k m x (b :: t) h
  obtain ⟨y', hy'odd, hy', hr'⟩ := hr
  -- y is odd: it is the state before the run's last row; recover from the row equation
  have h4 : 4 ∣ 3 * y + k := by
    have : 4 ∣ 2 ^ b := by
      have : (2:ℕ) ^ 2 ∣ 2 ^ b := pow_dvd_pow 2 hb
      simpa using this
    rw [← hy']
    exact Dvd.dvd.mul_right this y'
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk
  have hyodd : Odd y := Nat.odd_iff.mpr (by omega)
  have h2 : 2 ∣ y + k := by omega
  have h4' : ¬ 4 ∣ y + k := by omega
  refine ⟨y, y', hyodd, hy, hy', hr', ?_, ?_⟩
  · have hc : Nat.Coprime (2 ^ (m + 1)) (3 ^ m) := Nat.Coprime.pow _ _ (by norm_num)
    have hd : 2 ^ (m + 1) ∣ 3 ^ m * (x + k) := by
      rw [← hy]
      obtain ⟨c, hc'⟩ := h2
      exact ⟨c, by rw [hc']; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left hc hd)
  · intro hd
    apply h4'
    have hd' : 2 ^ m * 4 ∣ 2 ^ m * (y + k) := by
      rw [hy]
      have : 2 ^ (m + 2) = 2 ^ m * 4 := by ring
      rw [← this]
      exact dvd_mul_of_dvd_right hd _
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hd'


end SyracuseRunAux

namespace Brox

open SyracuseRunAux

lemma arc_exists (k : ℕ) : ∀ (w : List ℕ) (x : ℕ), SyRun k x w → ∃ y, RealizesArc k x w y := by
  intro w
  induction w with
  | nil => intro x _; exact ⟨x, rfl⟩
  | cons e es ih =>
    intro x h
    obtain ⟨z, hz, hstep, hrest⟩ := h
    obtain ⟨y, hy⟩ := ih z hrest
    exact ⟨y, z, hz, hstep, hy⟩

lemma arc_to_syRun (k : ℕ) : ∀ (w : List ℕ) (x y : ℕ), RealizesArc k x w y → SyRun k x w := by
  intro w
  induction w with
  | nil => intro x y _; trivial
  | cons e es ih =>
    intro x y h
    obtain ⟨z, hz, hstep, hrest⟩ := h
    exact ⟨z, hz, hstep, ih z y hrest⟩

lemma arc_append (k : ℕ) : ∀ (u v : List ℕ) (x y : ℕ), RealizesArc k x (u ++ v) y →
    ∃ z, RealizesArc k x u z ∧ RealizesArc k z v y := by
  intro u
  induction u with
  | nil => intro v x y h; exact ⟨x, rfl, by simpa using h⟩
  | cons e es ih =>
    intro v x y h
    obtain ⟨z, hz, hstep, hrest⟩ := h
    obtain ⟨z', h1, h2⟩ := ih v z y hrest
    exact ⟨z', ⟨z, hz, hstep, h1⟩, h2⟩

lemma arc_odd (k : ℕ) : ∀ (u : List ℕ) (x z : ℕ), RealizesArc k x u z → Odd x → Odd z := by
  intro u
  induction u with
  | nil => intro x z h hx; simp only [RealizesArc] at h; rw [h]; exact hx
  | cons e es ih =>
    intro x z h _
    obtain ⟨z1, hz1, _, hrest⟩ := h
    exact ih z1 z hrest hz1

lemma arc_pos_letters (k : ℕ) (hk : Odd k) :
    ∀ (u : List ℕ) (x z : ℕ), RealizesArc k x u z → Odd x → ∀ a ∈ u, 1 ≤ a := by
  intro u
  induction u with
  | nil => intro x z _ _ a ha; simp at ha
  | cons e es ih =>
    intro x z h hx a ha
    obtain ⟨z1, hz1, hstep, hrest⟩ := h
    have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk
    have hx2 : x % 2 = 1 := Nat.odd_iff.mp hx
    have hz2 : z1 % 2 = 1 := Nat.odd_iff.mp hz1
    have he : 1 ≤ e := by
      by_contra hne
      have : e = 0 := by omega
      subst this
      simp at hstep
      omega
    rcases List.mem_cons.mp ha with h1 | h1
    · rw [h1]; exact he
    · exact ih z1 z hrest hz1 a h1

lemma affine_gap (u : List ℕ) (hpos : ∀ a ∈ u, 1 ≤ a) :
    3 ^ u.length ≤ syracuseAffineConstant u + 2 ^ u.sum := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have ih' := ih (fun b hb => hpos b (by simp [hb]))
    have h2 : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    simp only [syracuseAffineConstant, List.length_cons, List.sum_cons]
    have e1 : 2 ^ (a + t.sum) = 2 ^ a * 2 ^ t.sum := pow_add _ _ _
    rw [e1, pow_succ]
    nlinarith [Nat.mul_le_mul h2 ih', Nat.zero_le (3 ^ t.length)]

lemma affine_gap_strict (u : List ℕ) (hpos : ∀ a ∈ u, 1 ≤ a) (hbig : ∃ a ∈ u, 2 ≤ a) :
    3 ^ u.length < syracuseAffineConstant u + 2 ^ u.sum := by
  induction u with
  | nil => simp at hbig
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hpos' : ∀ b ∈ t, 1 ≤ b := fun b hb => hpos b (by simp [hb])
    have ih0 := affine_gap t hpos'
    simp only [syracuseAffineConstant, List.length_cons, List.sum_cons]
    have e1 : 2 ^ (a + t.sum) = 2 ^ a * 2 ^ t.sum := pow_add _ _ _
    rw [e1, pow_succ]
    by_cases h2a : 2 ≤ a
    · have h4 : 4 ≤ 2 ^ a := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h2a
      have hp : 0 < 3 ^ t.length := by positivity
      nlinarith [Nat.mul_le_mul h4 ih0]
    · have ha1 : a = 1 := by omega
      subst ha1
      have hbig' : ∃ b ∈ t, 2 ≤ b := by
        obtain ⟨b, hb, hb2⟩ := hbig
        rcases List.mem_cons.mp hb with h | h
        · omega
        · exact ⟨b, h, hb2⟩
      have ih1 := ih hpos' hbig'
      norm_num
      omega

end Brox

namespace Brox

lemma getLast?_snoc (c : ℕ) (l : List ℕ) : (l ++ [c]).getLast? = some c := by
  simp

lemma big_count_run (m b : ℕ) (t : List ℕ) (hb : 2 ≤ b) :
    ((List.replicate m 1 ++ b :: t).filter (fun a => 2 ≤ a)).length =
      (t.filter (fun a => 2 ≤ a)).length + 1 := by
  have h : (List.replicate m 1).filter (fun a => 2 ≤ a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    rw [List.eq_of_mem_replicate ha]
    decide
  rw [List.filter_append, h]
  simp [hb]

lemma first_big (w : List ℕ) (hpos : ∀ a ∈ w, 1 ≤ a) (hbig : ∃ a ∈ w, 2 ≤ a) :
    ∃ (m b : ℕ) (t : List ℕ), w = List.replicate m 1 ++ b :: t ∧ 2 ≤ b := by
  induction w with
  | nil => simp at hbig
  | cons c w' ih =>
    by_cases hc : 2 ≤ c
    · exact ⟨0, c, w', by simp, hc⟩
    · have hc1 : c = 1 := by have := hpos c (by simp); omega
      subst hc1
      have hbig' : ∃ b ∈ w', 2 ≤ b := by
        obtain ⟨b, hb, hb2⟩ := hbig
        rcases List.mem_cons.mp hb with h | h
        · omega
        · exact ⟨b, h, hb2⟩
      obtain ⟨m, b, t, ht, hb⟩ := ih (fun b hb => hpos b (by simp [hb])) hbig'
      exact ⟨m + 1, b, t, by rw [ht]; simp [List.replicate_succ], hb⟩

lemma runs_exist : ∀ (n : ℕ) (w : List ℕ), w.length ≤ n → (∀ a ∈ w, 1 ≤ a) →
    (w = [] ∨ ∃ b, w.getLast? = some b ∧ 2 ≤ b) →
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 0 < p.1 ∧ 0 < p.2) ∧
      w = (L.map (fun p => runWord p.1 p.2)).flatten ∧
      L.length = (w.filter (fun a => 2 ≤ a)).length := by
  intro n
  induction n with
  | zero =>
    intro w hw _ _
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact ⟨[], by simp, by simp, by simp⟩
  | succ n ih =>
    intro w hw hpos hlast
    rcases hlast with h0 | ⟨b0, hb0, hb02⟩
    · subst h0
      exact ⟨[], by simp, by simp, by simp⟩
    · have hbig : ∃ a ∈ w, 2 ≤ a := ⟨b0, List.mem_of_getLast? hb0, hb02⟩
      obtain ⟨m, b, t, ht, hb⟩ := first_big w hpos hbig
      have htlen : t.length ≤ n := by
        have := congrArg List.length ht
        simp at this
        omega
      have htpos : ∀ a ∈ t, 1 ≤ a := fun a ha => hpos a (by rw [ht]; simp [ha])
      have htlast : t = [] ∨ ∃ b', t.getLast? = some b' ∧ 2 ≤ b' := by
        rcases t.eq_nil_or_concat with h | ⟨t', c, htc⟩
        · exact Or.inl h
        · right
          have hconc : t = t' ++ [c] := by rw [htc]; simp
          refine ⟨c, by rw [hconc]; simp, ?_⟩
          have : w.getLast? = some c := by
            have e : w = (List.replicate m 1 ++ b :: t') ++ [c] := by
              rw [ht, hconc]; simp
            rw [e]; exact getLast?_snoc c _
          rw [this] at hb0
          have := Option.some.inj hb0
          omega
      obtain ⟨L, hLpos, hLw, hLlen⟩ := ih t htlen htpos htlast
      refine ⟨(m + 1, b - 1) :: L, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with h | h
        · rw [h]; simp; omega
        · exact hLpos p h
      · rw [ht]
        conv_lhs => rw [hLw]
        simp only [List.map_cons, List.flatten_cons, runWord]
        have : b - 1 + 1 = b := by omega
        simp [this]
      · rw [ht, big_count_run m b t hb]
        simp [hLlen]

end Brox

namespace Brox

lemma runWord_length (a b : ℕ) (ha : 0 < a) : (runWord a b).length = a := by
  simp [runWord]; omega

lemma runWord_sum (a b : ℕ) (ha : 0 < a) : (runWord a b).sum = a + b := by
  simp [runWord]; omega

lemma flat_len (S : List (ℕ × ℕ)) (h : ∀ p ∈ S, 0 < p.1) :
    ((S.map (fun p => runWord p.1 p.2)).flatten).length = (S.map (fun p => p.1)).sum := by
  induction S with
  | nil => simp
  | cons p S ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
    rw [runWord_length _ _ (h p (by simp)), ih (fun q hq => h q (by simp [hq]))]

lemma flat_sum (S : List (ℕ × ℕ)) (h : ∀ p ∈ S, 0 < p.1) :
    ((S.map (fun p => runWord p.1 p.2)).flatten).sum = (S.map (fun p => p.1 + p.2)).sum := by
  induction S with
  | nil => simp
  | cons p S ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_append, List.sum_cons]
    rw [runWord_sum _ _ (h p (by simp)), ih (fun q hq => h q (by simp [hq]))]

lemma real_sum_comb (c : ℝ) (S : List (ℕ × ℕ)) :
    (S.map (fun p : ℕ × ℕ => (p.2 : ℝ) - c * (p.1 : ℝ))).sum =
      (((S.map (fun p => p.1 + p.2)).sum : ℕ) : ℝ) - (c + 1) * (((S.map (fun p => p.1)).sum : ℕ) : ℝ) := by
  induction S with
  | nil => simp
  | cons p S ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    push_cast
    ring

lemma cyclicSum_list (L : List (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) (hr : 0 < L.length)
    (f : Fin L.length → ℝ) (hf : ∀ i, f i = g (L.get i)) :
    ∀ (j m : ℕ), j + m ≤ L.length →
      cyclicSum hr f j m = (((L.drop j).take m).map g).sum := by
  intro j m
  induction m with
  | zero => intro _; simp [cyclicSum]
  | succ m ih =>
    intro hm
    rw [cyclicSum_succ hr f j m, ih (by omega)]
    have hlt : j + m < L.length := by omega
    have hmod : (j + m) % L.length = j + m := Nat.mod_eq_of_lt hlt
    have hat : cyclicAt hr f (j + m) = g (L[j + m]) := by
      unfold cyclicAt
      simp only [hmod]
      rw [hf]
      rfl
    rw [hat]
    have hlen : m < ((L.drop j).map g).length := by simp; omega
    have := List.sum_take_succ ((L.drop j).map g) m hlen
    rw [← List.map_take, ← List.map_take] at this
    rw [this]
    simp [List.getElem_drop]

end Brox

open Brox SyracuseRunAux in
/-- Effective local charge for an arc (core of the local charge theorem). -/
theorem charge_of_arc (k x₀ y r : ℕ) (B : ℝ) (w : List ℕ)
    (hk : Odd k) (hx : Odd x₀)
    (harc : RealizesArc k x₀ w y)
    (hlast : ∃ b, w.getLast? = some b ∧ 2 ≤ b)
    (hr : (w.filter (fun a => 2 ≤ a)).length = r)
    (hyB : (y : ℝ) ≤ (k : ℝ) * B) :
    (Real.logb 2 3 - 1) / (Real.logb 2 3 ^ r - 1) * (w.length : ℝ) <
      Real.logb 2 ((k : ℝ) * (B + 1)) +
        max 0 ((w.sum : ℝ) - Real.logb 2 3 * (w.length : ℝ)) := by
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk
  have hkpos : 0 < k := by omega
  have hpos := arc_pos_letters k hk w x₀ y harc hx
  -- 2. runs
  obtain ⟨L, hLpos, hLw, hLlen⟩ := runs_exist w.length w le_rfl hpos (Or.inr hlast)
  rw [← hr, ← hLlen]
  have hr0 : 0 < L.length := by
    rcases Nat.eq_zero_or_pos L.length with h | h
    · exfalso
      have hL : L = [] := List.length_eq_zero_iff.mp h
      rw [hL] at hLw
      obtain ⟨b, hb, _⟩ := hlast
      simp at hLw
      rw [hLw] at hb
      simp at hb
    · exact h
  -- 3. Brox selection
  set δ := Real.logb 2 3 with hδ
  have hδ1 : 1 < δ := by
    rw [hδ, Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  have hbrox := broxRunSpecialization hr0
    (fun i : Fin L.length => ((L.get i).1 : ℝ)) (fun i : Fin L.length => ((L.get i).2 : ℝ))
    (fun i => by show (0:ℝ) < ((L.get i).1 : ℝ); exact_mod_cast (hLpos _ (List.get_mem L i)).1)
    (fun i => by show (0:ℝ) < ((L.get i).2 : ℝ); exact_mod_cast (hLpos _ (List.get_mem L i)).2)
  obtain ⟨j, hj, hall⟩ := hbrox
  have hm := hall (L.length - j) (by omega) (by omega)
  set c : ℝ := δ - 1 with hc
  -- list form of the sums
  have hdrop : (L.drop j).take (L.length - j) = L.drop j := List.take_of_length_le (by simp)
  have hsuf := cyclicSum_list L (fun p => (p.2 : ℝ) - c * (p.1 : ℝ)) hr0
    (fun i => (L.get i).2 - c * (L.get i).1) (fun i => rfl) j (L.length - j) (by omega)
  have htot := cyclicSum_list L (fun p => (p.2 : ℝ) - c * (p.1 : ℝ)) hr0
    (fun i => (L.get i).2 - c * (L.get i).1) (fun i => rfl) 0 L.length (by omega)
  have htotA := cyclicSum_list L (fun p => (p.1 : ℝ)) hr0
    (fun i => (L.get i).1) (fun i => rfl) 0 L.length (by omega)
  have hjmod : j % L.length = j := Nat.mod_eq_of_lt hj
  have hat : cyclicAt hr0 (fun i : Fin L.length => ((L.get i).1 : ℝ)) j = ((L[j]).1 : ℝ) := by
    unfold cyclicAt
    simp only [hjmod]
    rfl
  rw [hdrop] at hsuf
  simp only [List.drop_zero, List.take_length] at htot htotA
  have hcT : cycleTotal hr0 (fun i : Fin L.length => ((L.get i).2 : ℝ) - c * ((L.get i).1 : ℝ)) =
      (L.map (fun p : ℕ × ℕ => (p.2 : ℝ) - c * (p.1 : ℝ))).sum := htot
  have hcA : cycleTotal hr0 (fun i : Fin L.length => ((L.get i).1 : ℝ)) =
      (L.map (fun p : ℕ × ℕ => (p.1 : ℝ))).sum := htotA
  -- split the word at the selected run
  have hS : L.drop j = L[j] :: L.drop (j + 1) := List.drop_eq_getElem_cons hj
  have hwsplit : w = ((L.take j).map (fun p => runWord p.1 p.2)).flatten ++
        ((L.drop j).map (fun p => runWord p.1 p.2)).flatten := by
    conv_lhs => rw [hLw]
    rw [← List.flatten_append, ← List.map_append,
      List.take_append_drop]
  rw [hwsplit] at harc
  obtain ⟨z, h1, h2⟩ := arc_append k _ _ x₀ y harc
  have hz : Odd z := arc_odd k _ x₀ z h1 hx
  obtain ⟨u, hu⟩ : ∃ u, u = ((L.drop j).map (fun p => runWord p.1 p.2)).flatten := ⟨_, rfl⟩
  rw [← hu] at h2
  have hp := hLpos (L[j]) (List.getElem_mem hj)
  have hform : u = List.replicate ((L[j]).1 - 1) 1 ++ ((L[j]).2 + 1) ::
      ((L.drop (j + 1)).map (fun p => runWord p.1 p.2)).flatten := by
    rw [hu, hS]
    simp only [List.map_cons, List.flatten_cons, runWord]
    simp
  have hz2 : z % 2 = 1 := Nat.odd_iff.mp hz
  have hzk : 0 < z + k := by omega
  have hsr : SyRun k z u := arc_to_syRun k u z y h2
  rw [hform] at hsr
  obtain ⟨_, _, _, _, _, _, hd, _⟩ :=
    syRun_run_entry k z ((L[j]).1 - 1) ((L[j]).2 + 1) _ hk (by omega) hsr
  have h2a : 2 ^ (L[j]).1 ≤ z + k := by
    have e : (L[j]).1 - 1 + 1 = (L[j]).1 := by omega
    rw [e] at hd
    exact Nat.le_of_dvd hzk hd
  have haff := realizesArc_affine h2
  have hupos := arc_pos_letters k hk u z y h2 hz
  have hubig : ∃ a ∈ u, 2 ≤ a := ⟨(L[j]).2 + 1, by rw [hform]; simp, by omega⟩
  have hgap := affine_gap_strict u hupos hubig
  have hnat : 3 ^ u.length * (z + k) < 2 ^ u.sum * (y + k) := by
    have h3 := Nat.mul_lt_mul_of_pos_left hgap hkpos
    nlinarith [haff, h3]
  have hnatle : 3 ^ u.length * 2 ^ (L[j]).1 < 2 ^ u.sum * (y + k) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ h2a) hnat
  have hreal' : ((3 : ℝ) ^ u.length * 2 ^ (L[j]).1) < 2 ^ u.sum * ((y : ℝ) + k) := by
    exact_mod_cast hnatle
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hreal'
  have hyk : 0 < (y : ℝ) + k := by positivity
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog
  simp only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hc1 : c + 1 = δ := by rw [hc]; ring
  have hKN := real_sum_comb c (L.drop j)
  have hKNtot := real_sum_comb c L
  rw [hc1] at hKN hKNtot
  have hlen_u : u.length = ((L.drop j).map (fun p => p.1)).sum := by
    rw [hu]; exact flat_len _ (fun q hq => (hLpos q (List.mem_of_mem_drop hq)).1)
  have hsum_u : u.sum = ((L.drop j).map (fun p => p.1 + p.2)).sum := by
    rw [hu]; exact flat_sum _ (fun q hq => (hLpos q (List.mem_of_mem_drop hq)).1)
  have hwlen : w.length = (L.map (fun p => p.1)).sum := by
    rw [hLw]; exact flat_len L (fun q hq => (hLpos q hq).1)
  have hwsum : w.sum = (L.map (fun p => p.1 + p.2)).sum := by
    rw [hLw]; exact flat_sum L (fun q hq => (hLpos q hq).1)
  have hcastA : (L.map (fun p : ℕ × ℕ => (p.1 : ℝ))).sum = (((L.map (fun p => p.1)).sum : ℕ) : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  beta_reduce at hm
  rw [← hδ, hat, hsuf, hcT, hcA, hcastA, hKN, hKNtot] at hm
  have hlogy : Real.logb 2 ((y : ℝ) + k) ≤ Real.logb 2 ((k : ℝ) * (B + 1)) := by
    apply Real.logb_le_logb_of_le (by norm_num) hyk
    nlinarith
  rw [← hlen_u, ← hsum_u] at hm hKN
  rw [← hwlen, ← hwsum] at hm hKNtot
  rw [← hδ] at hlog
  linarith

namespace CycleAux

lemma word_constant_append (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
      simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
      rw [ih, pow_add, pow_add]
      ring

lemma word_constant_odd (w : List ℕ) (hw : w ≠ [])
    (hpositive : ∀ a ∈ w, 0 < a) : Odd (syracuseAffineConstant w) := by
  cases w with
  | nil => contradiction
  | cons a w =>
      have ha : 0 < a := hpositive a (by simp)
      have htwo : Even ((2 : ℕ) ^ a) := even_two.pow_of_ne_zero (by omega)
      exact (show Odd ((3 : ℕ) ^ w.length) from (by decide : Odd (3 : ℕ)).pow).add_even
        (htwo.mul_right _)

lemma word_gap_odd (w : List ℕ) (hgap : 3 ^ w.length < 2 ^ w.sum) :
    Odd (2 ^ w.sum - 3 ^ w.length) := by
  have hsum : 0 < w.sum := by
    by_contra h; have hz : w.sum = 0 := by omega
    simp [hz] at hgap
  rw [Nat.odd_sub' hgap.le]
  exact iff_of_true ((by decide : Odd (3 : ℕ)).pow) (even_two.pow_of_ne_zero (by omega))

lemma word_rotation_balance (a : ℕ) (w : List ℕ) :
    2 ^ a * syracuseAffineConstant ((a :: w).rotate 1) + 3 ^ (a :: w).length =
      3 * syracuseAffineConstant (a :: w) + 2 ^ (a :: w).sum := by
  simp only [List.rotate_cons_succ, List.rotate_zero, word_constant_append,
    List.sum_cons, List.length_cons, syracuseAffineConstant,
    List.length_nil, pow_zero, mul_zero, add_zero]
  rw [pow_add, pow_succ]
  ring

lemma word_rotation_row (a : ℕ) (w : List ℕ)
    (hgap : 3 ^ (a :: w).length < 2 ^ (a :: w).sum) :
    2 ^ a * syracuseAffineConstant ((a :: w).rotate 1) =
      3 * syracuseAffineConstant (a :: w) + (2 ^ (a :: w).sum - 3 ^ (a :: w).length) := by
  have h := word_rotation_balance a w
  omega

/-- The cycle state at which `w.rotate i` is read. -/
def cycX (w : List ℕ) (i : ℕ) : ℕ :=
  syracuseAffineConstant (w.rotate i) / (2 ^ w.sum - 3 ^ w.length)

/-- The letter applied at step `m` (cyclic). -/
def cycLetter (w : List ℕ) (m : ℕ) : ℕ := w.getD (m % w.length) 0

lemma cycX_mul (w : List ℕ) (i : ℕ)
    (hcycle : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i)) :
    (2 ^ w.sum - 3 ^ w.length) * cycX w i = syracuseAffineConstant (w.rotate i) :=
  Nat.mul_div_cancel' hcycle

lemma cycX_mod (w : List ℕ) (m : ℕ) : cycX w (m % w.length) = cycX w m := by
  unfold cycX
  rw [List.rotate_mod]

lemma cycLetter_mod (w : List ℕ) (m : ℕ) : cycLetter w (m % w.length) = cycLetter w m := by
  unfold cycLetter
  rw [Nat.mod_mod]

lemma cycLetter_pos (w : List ℕ) (hw : w ≠ []) (hpos : ∀ a ∈ w, 0 < a) (m : ℕ) :
    1 ≤ cycLetter w m := by
  unfold cycLetter
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  have hlt : m % w.length < w.length := Nat.mod_lt _ hlen
  rw [List.getD_eq_getElem _ _ hlt]
  exact hpos _ (List.getElem_mem hlt)

lemma cycX_odd (w : List ℕ) (hw : w ≠ []) (hpos : ∀ a ∈ w, 0 < a)
    (hcycle : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i))
    (i : ℕ) : Odd (cycX w i) := by
  have hrne : w.rotate i ≠ [] := by simpa using hw
  have hrpos : ∀ a ∈ w.rotate i, 0 < a := fun a ha => hpos a ((List.mem_rotate).mp ha)
  have h1 := word_constant_odd (w.rotate i) hrne hrpos
  rw [← cycX_mul w i (hcycle i)] at h1
  exact Nat.Odd.of_mul_right h1

lemma cycX_floor (w : List ℕ) (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hcycle : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i))
    (hbase : ∀ i : ℕ, 2310000 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (i : ℕ) : 2310000 ≤ cycX w i := by
  have h := hbase i
  rw [← cycX_mul w i (hcycle i)] at h
  have hD : 0 < 2 ^ w.sum - 3 ^ w.length := Nat.sub_pos_of_lt hgap
  nlinarith

lemma cycX_step (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hcycle : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i))
    (i : ℕ) : 2 ^ cycLetter w i * cycX w (i + 1) = 3 * cycX w i + 1 := by
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  have hrne : w.rotate i ≠ [] := by simpa using hw
  obtain ⟨a, tl, hrot⟩ : ∃ a tl, w.rotate i = a :: tl := by
    cases h : w.rotate i with
    | nil => exact absurd h hrne
    | cons a tl => exact ⟨a, tl, rfl⟩
  have hlt : i % w.length < w.length := Nat.mod_lt _ hlen
  have ha : a = cycLetter w i := by
    have h0 := List.getElem_rotate w i 0 (by simpa using hlen)
    simp only [hrot] at h0
    unfold cycLetter
    rw [List.getD_eq_getElem _ _ hlt]
    simpa using h0
  have hsum : (a :: tl).sum = w.sum := by
    rw [← hrot]; exact (List.rotate_perm w i).sum_eq
  have hlenr : (a :: tl).length = w.length := by
    rw [← hrot]; exact List.length_rotate w i
  have hgap' : 3 ^ (a :: tl).length < 2 ^ (a :: tl).sum := by
    rw [hsum, hlenr]; exact hgap
  have hrow := word_rotation_row a tl hgap'
  rw [← hrot, List.rotate_rotate] at hrow
  rw [(List.rotate_perm w i).sum_eq, List.length_rotate] at hrow
  have h1 := cycX_mul w i (hcycle i)
  have h2 := cycX_mul w (i + 1) (hcycle (i + 1))
  rw [← ha]
  have hD : 0 < 2 ^ w.sum - 3 ^ w.length := Nat.sub_pos_of_lt hgap
  have e : (2 ^ w.sum - 3 ^ w.length) * (2 ^ a * cycX w (i + 1)) =
      (2 ^ w.sum - 3 ^ w.length) * (3 * cycX w i + 1) := by
    calc (2 ^ w.sum - 3 ^ w.length) * (2 ^ a * cycX w (i + 1))
        = 2 ^ a * ((2 ^ w.sum - 3 ^ w.length) * cycX w (i + 1)) := by ring
      _ = 2 ^ a * syracuseAffineConstant (w.rotate (i + 1)) := by rw [h2]
      _ = 3 * syracuseAffineConstant (w.rotate i) + (2 ^ w.sum - 3 ^ w.length) := by
          exact hrow
      _ = 3 * ((2 ^ w.sum - 3 ^ w.length) * cycX w i) + (2 ^ w.sum - 3 ^ w.length) := by rw [h1]
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_left hD e

end CycleAux

namespace CycleAux

lemma row_bound (a x x' : ℕ) (ha : 1 ≤ a) (h : 2 ^ a * x' = 3 * x + 1) (hx' : 0 < x') :
    Real.logb 2 ((x' : ℝ) + 1) ≤ Real.logb 2 ((x : ℝ) + 1) + Real.logb 2 3 - a +
      (if 2 ≤ a then 1 / ((x' : ℝ) * Real.log 2) else 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy : (0 : ℝ) < x' := by exact_mod_cast hx'
  have hz : (0 : ℝ) ≤ x := by positivity
  have hR : (2 : ℝ) ^ a * x' = 3 * x + 1 := by exact_mod_cast h
  by_cases h2 : 2 ≤ a
  · rw [if_pos h2]
    have hρ : (2 : ℝ) ^ a * ((x' : ℝ) + 1) = 3 * ((x : ℝ) + 1) + ((2 : ℝ) ^ a - 2) := by
      linarith
    have hden : (0 : ℝ) < 3 * ((x : ℝ) + 1) := by positivity
    have h2a : (2 : ℝ) ≤ 2 ^ a := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    have hρlog := Real.log_le_sub_one_of_pos
      (show 0 < (2 : ℝ) ^ a * ((x' : ℝ) + 1) / (3 * ((x : ℝ) + 1)) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hρlog
    have hfrac : (2 : ℝ) ^ a * ((x' : ℝ) + 1) / (3 * ((x : ℝ) + 1)) - 1 ≤ 1 / (x' : ℝ) := by
      rw [div_sub_one hden.ne', div_le_div_iff₀ hden hy]
      nlinarith
    have hl1 : Real.log ((2 : ℝ) ^ a * ((x' : ℝ) + 1)) = a * Real.log 2 + Real.log ((x' : ℝ) + 1) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hl3 : Real.log (3 * ((x : ℝ) + 1)) = Real.log 3 + Real.log ((x : ℝ) + 1) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    have hkey : Real.log ((x' : ℝ) + 1) ≤
        Real.log ((x : ℝ) + 1) + Real.log 3 - a * Real.log 2 + 1 / (x' : ℝ) := by
      linarith
    simp only [Real.logb]
    have e : Real.log ((x : ℝ) + 1) / Real.log 2 + Real.log 3 / Real.log 2 - a +
        1 / ((x' : ℝ) * Real.log 2) =
        (Real.log ((x : ℝ) + 1) + Real.log 3 - a * Real.log 2 + 1 / (x' : ℝ)) / Real.log 2 := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hkey hl2.le
  · have ha1 : a = 1 := by omega
    subst ha1
    rw [if_neg h2]
    have h1 : (2 : ℝ) * ((x' : ℝ) + 1) = 3 * ((x : ℝ) + 1) := by linarith
    have h3 := congrArg (Real.logb 2) h1
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num)] at h3
    push_cast
    linarith

end CycleAux

namespace CycleAux

/-- Bundle of the hypotheses on a cycle word. -/
structure CycHyp (w : List ℕ) : Prop where
  ne : w ≠ []
  pos : ∀ a ∈ w, 0 < a
  gap : 3 ^ w.length < 2 ^ w.sum
  cyc : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i)
  base : ∀ i : ℕ, 2310000 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i)

lemma arc_snoc (k x z y a : ℕ) (u : List ℕ) (hu : Brox.RealizesArc k x u z) (hy : Odd y)
    (hstep : 2 ^ a * y = 3 * z + k) : Brox.RealizesArc k x (u ++ [a]) y := by
  induction u generalizing x with
  | nil =>
    simp only [Brox.RealizesArc] at hu
    subst hu
    exact ⟨y, hy, hstep, rfl⟩
  | cons e es ih =>
    obtain ⟨z1, hz1, hs1, hr1⟩ := hu
    exact ⟨z1, hz1, hs1, ih z1 hr1⟩

lemma arc_cyc (w : List ℕ) (H : CycHyp w) (i : ℕ) :
    ∀ d : ℕ, Brox.RealizesArc 1 (cycX w i) ((List.range d).map (fun t => cycLetter w (i + t)))
      (cycX w (i + d)) := by
  intro d
  induction d with
  | zero => simp [Brox.RealizesArc]
  | succ d ih =>
    rw [List.range_succ, List.map_append]
    apply arc_snoc 1 _ (cycX w (i + d)) _ _ _ ih (cycX_odd w H.ne H.pos H.cyc (i + (d + 1)))
    have hstep := cycX_step w H.ne H.gap H.cyc (i + d)
    rw [Nat.add_assoc] at hstep
    simpa using hstep

lemma list_sum_range (g : ℕ → ℕ) (d : ℕ) :
    ((List.range d).map g).sum = ∑ t ∈ Finset.range d, g t := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma list_count_range (g : ℕ → ℕ) (d : ℕ) :
    (((List.range d).map g).filter (fun a => 2 ≤ a)).length =
      ∑ t ∈ Finset.range d, (if 2 ≤ g t then 1 else 0) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih,
      Finset.sum_range_succ]
    by_cases h : 2 ≤ g d <;> simp [h]

lemma tele_bound (w : List ℕ) (H : CycHyp w) (i : ℕ) :
    ∀ n : ℕ, Real.logb 2 ((cycX w (i + n) : ℝ) + 1) ≤
      Real.logb 2 ((cycX w i : ℝ) + 1) + n * Real.logb 2 3 -
        (∑ t ∈ Finset.range n, (cycLetter w (i + t) : ℝ)) +
        ∑ t ∈ Finset.range n,
          (if 2 ≤ cycLetter w (i + t) then 1 / ((cycX w (i + t + 1) : ℝ) * Real.log 2) else 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hx' : 0 < cycX w (i + n + 1) := by
      have := cycX_floor w H.gap H.cyc H.base (i + n + 1)
      omega
    have hr := row_bound (cycLetter w (i + n)) (cycX w (i + n)) (cycX w (i + n + 1))
      (cycLetter_pos w H.ne H.pos _) (cycX_step w H.ne H.gap H.cyc (i + n)) hx'
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have e : i + (n + 1) = i + n + 1 := by ring
    rw [e]
    push_cast
    linarith

end CycleAux

namespace CycleAux

lemma arc_ineq (w : List ℕ) (H : CycHyp w) (i m r Bn : ℕ) (hBn : 0 < Bn)
    (hstart : cycX w i ≤ Bn) (hend : cycX w (i + (m + 1)) ≤ Bn)
    (hlast : 2 ≤ cycLetter w (i + m))
    (hmid : ∀ t : ℕ, t < m → 2 ≤ cycLetter w (i + t) → Bn < cycX w (i + t + 1))
    (hr : ∑ t ∈ Finset.range (m + 1), (if 2 ≤ cycLetter w (i + t) then 1 else 0) = r) :
    ((m + 1 : ℕ) : ℝ) < (Real.logb 2 3 ^ r - 1) / (Real.logb 2 3 - 1) *
      (Real.logb 2 ((Bn : ℝ) + 1) + 1 / (2310000 * Real.log 2) +
        ((r : ℝ) - 1) / ((Bn : ℝ) * Real.log 2)) := by
  have hδ : 1 < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ := Real.logb 2 3 with hδdef
  have hBn' : (0 : ℝ) < Bn := by exact_mod_cast hBn
  -- the arc and the charge
  set u : List ℕ := (List.range (m + 1)).map (fun t => cycLetter w (i + t)) with hu
  have harc := arc_cyc w H i (m + 1)
  have hulast : ∃ b, u.getLast? = some b ∧ 2 ≤ b := by
    refine ⟨cycLetter w (i + m), ?_, hlast⟩
    rw [hu, List.range_succ, List.map_append]
    simp
  have hrlen : (u.filter (fun a => 2 ≤ a)).length = r := by
    rw [hu, list_count_range]; exact hr
  have hcharge := charge_of_arc 1 (cycX w i) (cycX w (i + (m + 1))) r
    (cycX w (i + (m + 1)) : ℝ) u (by decide) (cycX_odd w H.ne H.pos H.cyc i) harc hulast hrlen
    (by simp)
  have hulen : u.length = m + 1 := by simp [hu]
  have husum : (u.sum : ℝ) = ∑ t ∈ Finset.range (m + 1), (cycLetter w (i + t) : ℝ) := by
    rw [hu, list_sum_range]; push_cast; rfl
  rw [hulen] at hcharge
  rw [husum] at hcharge
  push_cast at hcharge
  simp only [one_mul] at hcharge
  -- telescoped bound
  have htele := tele_bound w H i (m + 1)
  -- bound on the correction sum
  set e : ℕ → ℝ := fun t =>
    if 2 ≤ cycLetter w (i + t) then 1 / ((cycX w (i + t + 1) : ℝ) * Real.log 2) else 0 with he
  have hr1n : 1 ≤ r := by
    rw [← hr, Finset.sum_range_succ]
    simp [hlast]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1n
  have hrsum : ∑ t ∈ Finset.range m, (if 2 ≤ cycLetter w (i + t) then (1 : ℝ) else 0) = (r : ℝ) - 1 := by
    have h := hr
    rw [Finset.sum_range_succ, if_pos hlast] at h
    have h' : ∑ t ∈ Finset.range m, (if 2 ≤ cycLetter w (i + t) then 1 else 0) = r - 1 := by omega
    have : ((∑ t ∈ Finset.range m, (if 2 ≤ cycLetter w (i + t) then 1 else 0) : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) := by
      rw [h']
    push_cast [Finset.sum_boole] at this ⊢
    rw [Nat.cast_sub (by omega)] at this
    simpa using this
  have hei : ∀ t ∈ Finset.range m, e t ≤
      (if 2 ≤ cycLetter w (i + t) then (1 : ℝ) else 0) * (1 / ((Bn : ℝ) * Real.log 2)) := by
    intro t ht
    have htm : t < m := Finset.mem_range.mp ht
    by_cases hb : 2 ≤ cycLetter w (i + t)
    · simp only [he, if_pos hb, one_mul]
      have := hmid t htm hb
      have hX : (Bn : ℝ) ≤ cycX w (i + t + 1) := by exact_mod_cast this.le
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right hX hl2.le
    · simp [he, hb]
  have hsum_e : ∑ t ∈ Finset.range m, e t ≤ ((r : ℝ) - 1) / ((Bn : ℝ) * Real.log 2) := by
    calc ∑ t ∈ Finset.range m, e t
        ≤ ∑ t ∈ Finset.range m, (if 2 ≤ cycLetter w (i + t) then (1 : ℝ) else 0) *
            (1 / ((Bn : ℝ) * Real.log 2)) := Finset.sum_le_sum hei
      _ = (∑ t ∈ Finset.range m, (if 2 ≤ cycLetter w (i + t) then (1 : ℝ) else 0)) *
            (1 / ((Bn : ℝ) * Real.log 2)) := by rw [Finset.sum_mul]
      _ = ((r : ℝ) - 1) / ((Bn : ℝ) * Real.log 2) := by rw [hrsum]; ring
  have hlast_e : e m ≤ 1 / (2310000 * Real.log 2) := by
    simp only [he, if_pos hlast]
    have hX : (2310000 : ℝ) ≤ cycX w (i + m + 1) := by
      exact_mod_cast cycX_floor w H.gap H.cyc H.base (i + m + 1)
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right hX hl2.le
  have hEtot : ∑ t ∈ Finset.range (m + 1), e t ≤
      1 / (2310000 * Real.log 2) + ((r : ℝ) - 1) / ((Bn : ℝ) * Real.log 2) := by
    rw [Finset.sum_range_succ]; linarith
  -- endpoints
  have hU0 : Real.logb 2 ((cycX w i : ℝ) + 1) ≤ Real.logb 2 ((Bn : ℝ) + 1) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (cycX w i : ℝ) ≤ Bn := by exact_mod_cast hstart
    linarith
  have hUd : Real.logb 2 ((cycX w (i + (m + 1)) : ℝ) + 1) ≤ Real.logb 2 ((Bn : ℝ) + 1) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (cycX w (i + (m + 1)) : ℝ) ≤ Bn := by exact_mod_cast hend
    linarith
  have hE0 : 0 ≤ ∑ t ∈ Finset.range (m + 1), e t := by
    apply Finset.sum_nonneg
    intro t _
    simp only [he]
    split_ifs
    · positivity
    · exact le_rfl
  have hrne : 0 < δ ^ r - 1 := by
    have : 1 < δ ^ r := one_lt_pow₀ hδ (by omega : r ≠ 0)
    linarith
  -- the final inequality
  have hmain : (δ - 1) / (δ ^ r - 1) * ((m + 1 : ℕ) : ℝ) <
      Real.logb 2 ((Bn : ℝ) + 1) + (1 / (2310000 * Real.log 2) +
        ((r : ℝ) - 1) / ((Bn : ℝ) * Real.log 2)) := by
    push_cast at hcharge ⊢
    rcases le_or_gt 0 ((∑ t ∈ Finset.range (m + 1), (cycLetter w (i + t) : ℝ)) - δ * ((m : ℝ) + 1)) with hp | hn
    · rw [max_eq_right hp] at hcharge
      push_cast at htele
      linarith
    · rw [max_eq_left hn.le] at hcharge
      linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hrne] at hmain
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith : 0 < δ - 1)]
  have : ((m + 1 : ℕ) : ℝ) * (δ - 1) =
      (δ - 1) * ((m + 1 : ℕ) : ℝ) := by ring
  rw [this]
  push_cast at hmain ⊢
  nlinarith [hmain]

end CycleAux

namespace CycleAux

lemma sum_getD (l : List ℕ) : l.sum = ∑ t ∈ Finset.range l.length, l.getD t 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih]
    ring

lemma count_getD (l : List ℕ) :
    (l.filter (fun a => 2 ≤ a)).length =
      ∑ t ∈ Finset.range l.length, (if 2 ≤ l.getD t 0 then 1 else 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih]
    by_cases h : 2 ≤ a <;> simp [h, add_comm]

lemma cycX_ge_min (w : List ℕ) (hw : w ≠ []) (i0 : ℕ)
    (hmin : ∀ t, t < w.length → cycX w i0 ≤ cycX w t) (t : ℕ) : cycX w i0 ≤ cycX w t := by
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  rw [← cycX_mod w t]
  exact hmin _ (Nat.mod_lt _ hlen)

lemma exists_low (w : List ℕ) (H : CycHyp w)
    (hpade : 1 / (2 ^ 100 * (w.length : ℝ) ^ 75) <
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) :
    ∃ i0 : ℕ, i0 < w.length ∧ 2 ≤ cycLetter w (i0 + w.length - 1) ∧
      cycX w i0 ≤ 2 ^ 100 * w.length ^ 76 := by
  have hlen : 0 < w.length := List.length_pos_iff.mpr H.ne
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hlen⟩
  obtain ⟨i0, hi0mem, hi0min⟩ := Finset.exists_min_image (Finset.range w.length) (cycX w) hne
  have hi0 : i0 < w.length := Finset.mem_range.mp hi0mem
  have hmin : ∀ t, cycX w i0 ≤ cycX w t :=
    cycX_ge_min w H.ne i0 (fun t ht => hi0min t (Finset.mem_range.mpr ht))
  have hper : cycX w (i0 + w.length) = cycX w i0 := by
    rw [← cycX_mod w (i0 + w.length), Nat.add_mod_right, Nat.mod_eq_of_lt hi0]
  have hfloor := cycX_floor w H.gap H.cyc H.base
  have hM : (0 : ℝ) < cycX w i0 := by
    have := hfloor i0
    exact_mod_cast (by omega : 0 < cycX w i0)
  refine ⟨i0, hi0, ?_, ?_⟩
  · -- run entry
    have hstep := cycX_step w H.ne H.gap H.cyc (i0 + w.length - 1)
    have e1 : i0 + w.length - 1 + 1 = i0 + w.length := by omega
    rw [e1, hper] at hstep
    have hge := hmin (i0 + w.length - 1)
    have hpos := cycLetter_pos w H.ne H.pos (i0 + w.length - 1)
    by_contra hlt
    have h1 : cycLetter w (i0 + w.length - 1) = 1 := by omega
    rw [h1] at hstep
    have := hfloor i0
    omega
  · -- lowness from the Pade input
    have hp : (0 : ℝ) < w.length := by exact_mod_cast hlen
    have hlog : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 =
        ∑ t ∈ Finset.range w.length, Real.log (1 + 1 / (3 * (cycX w t : ℝ))) := by
      have hx : ∀ t, (0 : ℝ) < cycX w t := by
        intro t
        have := hfloor t
        exact_mod_cast (by omega : 0 < cycX w t)
      have hrow : ∀ t, (cycLetter w t : ℝ) * Real.log 2 + Real.log (cycX w (t + 1)) =
          Real.log 3 + Real.log (cycX w t) + Real.log (1 + 1 / (3 * (cycX w t : ℝ))) := by
        intro t
        have h := cycX_step w H.ne H.gap H.cyc t
        have hR : (2 : ℝ) ^ cycLetter w t * cycX w (t + 1) = 3 * cycX w t + 1 := by
          exact_mod_cast h
        have h1 : Real.log ((2 : ℝ) ^ cycLetter w t * cycX w (t + 1)) =
            (cycLetter w t : ℝ) * Real.log 2 + Real.log (cycX w (t + 1)) := by
          rw [Real.log_mul (by positivity) (hx _).ne', Real.log_pow]
        have h2 : (3 : ℝ) * cycX w t + 1 = 3 * cycX w t * (1 + 1 / (3 * (cycX w t : ℝ))) := by
          field_simp [(hx t).ne']
        have h3 : Real.log (3 * (cycX w t : ℝ) * (1 + 1 / (3 * (cycX w t : ℝ)))) =
            Real.log 3 + Real.log (cycX w t) + Real.log (1 + 1 / (3 * (cycX w t : ℝ))) := by
          rw [Real.log_mul (mul_pos (by norm_num) (hx t)).ne' (by have := hx t; positivity),
            Real.log_mul (by norm_num) (hx _).ne']
        rw [← h1, hR, h2, h3]
      have hs := Finset.sum_congr rfl (fun t (_ : t ∈ Finset.range w.length) => hrow t)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
      have hshift : ∑ t ∈ Finset.range w.length, Real.log (cycX w (t + 1)) =
          ∑ t ∈ Finset.range w.length, Real.log (cycX w t) := by
        have h1 := Finset.sum_range_succ' (fun t => Real.log (cycX w t)) w.length
        have h2 := Finset.sum_range_succ (fun t => Real.log (cycX w t)) w.length
        have h3 : cycX w w.length = cycX w 0 := by
          have := cycX_mod w w.length
          rw [Nat.mod_self] at this
          exact this.symm
        rw [h3] at h2
        linarith
      have hsumletter : ∑ t ∈ Finset.range w.length, (cycLetter w t : ℝ) = (w.sum : ℝ) := by
        rw [sum_getD w]
        push_cast
        apply Finset.sum_congr rfl
        intro t ht
        unfold cycLetter
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]
      rw [← Finset.sum_mul, hsumletter] at hs
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      linarith
    have hbound : ∑ t ∈ Finset.range w.length, Real.log (1 + 1 / (3 * (cycX w t : ℝ))) ≤
        (w.length : ℝ) * (1 / (3 * (cycX w i0 : ℝ))) := by
      calc ∑ t ∈ Finset.range w.length, Real.log (1 + 1 / (3 * (cycX w t : ℝ)))
          ≤ ∑ t ∈ Finset.range w.length, (1 / (3 * (cycX w i0 : ℝ))) := by
            apply Finset.sum_le_sum
            intro t _
            have hxt : (0 : ℝ) < cycX w t := by
              have := hfloor t
              exact_mod_cast (by omega : 0 < cycX w t)
            have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (cycX w t : ℝ)) by positivity)
            have h2 : 1 / (3 * (cycX w t : ℝ)) ≤ 1 / (3 * (cycX w i0 : ℝ)) := by
              apply one_div_le_one_div_of_le (by positivity)
              have : (cycX w i0 : ℝ) ≤ cycX w t := by exact_mod_cast hmin t
              linarith
            linarith
        _ = (w.length : ℝ) * (1 / (3 * (cycX w i0 : ℝ))) := by simp
    have hpade' : 1 / (2 ^ 100 * (w.length : ℝ) ^ 75) <
        (w.length : ℝ) * (1 / (3 * (cycX w i0 : ℝ))) :=
      lt_of_lt_of_le hpade (hlog.le.trans hbound)
    -- 1/(2^100 p^75) < p * (1/(3 M))
    have hlt : 3 * (cycX w i0 : ℝ) < 2 ^ 100 * (w.length : ℝ) ^ 76 := by
      have h1 : 1 / (2 ^ 100 * (w.length : ℝ) ^ 75) < (w.length : ℝ) / (3 * cycX w i0) := by
        rwa [mul_one_div] at hpade'
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
      have e : (2 : ℝ) ^ 100 * (w.length : ℝ) ^ 76 = 2 ^ 100 * (w.length : ℝ) ^ 75 * w.length := by ring
      rw [e]
      nlinarith
    have : (cycX w i0 : ℝ) ≤ 2 ^ 100 * (w.length : ℝ) ^ 76 := by linarith
    exact_mod_cast this

end CycleAux

namespace CycleAux

lemma sum_shift (f : ℕ → ℕ) (p : ℕ) (hf : ∀ m, f (m + p) = f m) :
    ∀ a : ℕ, ∑ t ∈ Finset.range p, f (a + t) = ∑ t ∈ Finset.range p, f t := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := Finset.sum_range_succ' (fun t => f (a + t)) p
    have h2 := Finset.sum_range_succ (fun t => f (a + t)) p
    have h3 : f (a + p) = f (a + 0) := by rw [hf]; rfl
    have h4 : ∑ t ∈ Finset.range p, f (a + (t + 1)) = ∑ t ∈ Finset.range p, f (a + t) := by
      try simp only at h1 h2
      omega
    rw [← ih, ← h4]
    apply Finset.sum_congr rfl
    intro t _
    rw [show a + 1 + t = a + (t + 1) by ring]

lemma geom_avg_step (δ : ℝ) (hδ : 1 ≤ δ) (n : ℕ) :
    ((n : ℝ) + 1) * ∑ j ∈ Finset.range n, δ ^ j ≤ (n : ℝ) * ∑ j ∈ Finset.range (n + 1), δ ^ j := by
  rw [Finset.sum_range_succ]
  have h : ∑ j ∈ Finset.range n, δ ^ j ≤ n * δ ^ n := by
    calc ∑ j ∈ Finset.range n, δ ^ j ≤ ∑ j ∈ Finset.range n, δ ^ n := by
          apply Finset.sum_le_sum
          intro j hj
          exact pow_le_pow_right₀ hδ (Finset.mem_range.mp hj).le
      _ = n * δ ^ n := by simp
  nlinarith

lemma geom_avg_mono (δ : ℝ) (hδ : 1 ≤ δ) (r R : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) :
    (R : ℝ) * ∑ j ∈ Finset.range r, δ ^ j ≤ (r : ℝ) * ∑ j ∈ Finset.range R, δ ^ j := by
  induction R, hrR using Nat.le_induction with
  | base => exact le_rfl
  | succ R hrR ih =>
    have hR : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    have hstep := geom_avg_step δ hδ R
    have hr0 : (0 : ℝ) ≤ r := by positivity
    generalize hSr : ∑ j ∈ Finset.range r, δ ^ j = Sr at *
    generalize hSR : ∑ j ∈ Finset.range R, δ ^ j = SR at *
    generalize hSR1 : ∑ j ∈ Finset.range (R + 1), δ ^ j = SR1 at *
    have h1 : (R : ℝ) * (((R : ℝ) + 1) * Sr) ≤ (R : ℝ) * ((r : ℝ) * SR1) := by
      nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1),
        mul_le_mul_of_nonneg_left hstep hr0]
    have h2 := le_of_mul_le_mul_left h1 hR
    push_cast
    exact h2

end CycleAux

namespace CycleAux

lemma gmono (δ L e0 eB : ℝ) (hδ : 1 ≤ δ) (hL : 0 ≤ L) (he0 : 0 ≤ e0) (heB : 0 ≤ eB)
    (r R : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) :
    (∑ j ∈ Finset.range r, δ ^ j) * (L + e0 + ((r : ℝ) - 1) * eB) * (R : ℝ) ≤
      (∑ j ∈ Finset.range R, δ ^ j) * (L + e0 + ((R : ℝ) - 1) * eB) * (r : ℝ) := by
  have hrR' : (r : ℝ) ≤ R := by exact_mod_cast hrR
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hQr : 0 ≤ L + e0 + ((r : ℝ) - 1) * eB := by nlinarith
  have hQ : L + e0 + ((r : ℝ) - 1) * eB ≤ L + e0 + ((R : ℝ) - 1) * eB := by nlinarith
  have hSR : 0 ≤ ∑ j ∈ Finset.range R, δ ^ j := Finset.sum_nonneg (fun j _ => by positivity)
  have hm := geom_avg_mono δ hδ r R hr hrR
  have hr0 : (0 : ℝ) ≤ r := by positivity
  calc (∑ j ∈ Finset.range r, δ ^ j) * (L + e0 + ((r : ℝ) - 1) * eB) * (R : ℝ)
      = ((R : ℝ) * ∑ j ∈ Finset.range r, δ ^ j) * (L + e0 + ((r : ℝ) - 1) * eB) := by ring
    _ ≤ ((r : ℝ) * ∑ j ∈ Finset.range R, δ ^ j) * (L + e0 + ((r : ℝ) - 1) * eB) :=
        mul_le_mul_of_nonneg_right hm hQr
    _ ≤ ((r : ℝ) * ∑ j ∈ Finset.range R, δ ^ j) * (L + e0 + ((R : ℝ) - 1) * eB) :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = _ := by ring

end CycleAux

namespace CycleAux

lemma cycLetter_congr (w : List ℕ) (x y : ℕ) (h : x % w.length = y % w.length) :
    cycLetter w x = cycLetter w y := by
  unfold cycLetter; rw [h]

lemma letter_mod_shift (w : List ℕ) (hw : w ≠ []) (m : ℕ) :
    cycLetter w (m % w.length + w.length - 1) = cycLetter w (m + w.length - 1) := by
  apply cycLetter_congr
  have hlen : 0 < w.length := List.length_pos_iff.mpr hw
  have h := Nat.mod_add_div m w.length
  have e : m + w.length - 1 = (m % w.length + w.length - 1) + w.length * (m / w.length) := by
    omega
  rw [e, Nat.add_mul_mod_self_left]

lemma chain (w : List ℕ) (H : CycHyp w) (R Bn : ℕ) (hBn : 0 < Bn) (lowRun : ℕ → Prop)
    (hlow : ∀ i, lowRun i ↔ (i < w.length ∧ 2 ≤ cycLetter w (i + w.length - 1) ∧ cycX w i ≤ Bn))
    (γ : ℝ)
    (hγ : ∀ r : ℕ, 1 ≤ r → r ≤ R →
      (Real.logb 2 3 ^ r - 1) / (Real.logb 2 3 - 1) *
        (Real.logb 2 ((Bn : ℝ) + 1) + 1 / (2310000 * Real.log 2) +
          ((r : ℝ) - 1) / ((Bn : ℝ) * Real.log 2)) ≤ γ * r)
    (HR : ∀ i d : ℕ, lowRun i → 1 ≤ d → d ≤ w.length → lowRun ((i + d) % w.length) →
      (∀ t : ℕ, 0 < t → t < d → ¬ lowRun ((i + t) % w.length)) →
      ((Finset.range d).filter (fun t => 2 ≤ w.getD ((i + t) % w.length) 0)).card ≤ R) :
    ∀ n a : ℕ, 1 ≤ n → n ≤ w.length → lowRun (a % w.length) → lowRun ((a + n) % w.length) →
      (n : ℝ) < γ * ∑ t ∈ Finset.range n, (if 2 ≤ cycLetter w (a + t) then (1 : ℝ) else 0) := by
  classical
  have hlen : 0 < w.length := List.length_pos_iff.mpr H.ne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a h1 hnp hlowa hlown
    have hex : ∃ d, 1 ≤ d ∧ d ≤ n ∧ lowRun ((a + d) % w.length) := ⟨n, h1, le_rfl, hlown⟩
    obtain ⟨hd1, hdn, hdlow⟩ := Nat.find_spec hex
    have hmin : ∀ t, t < Nat.find hex → ¬ (1 ≤ t ∧ t ≤ n ∧ lowRun ((a + t) % w.length)) :=
      fun t ht => Nat.find_min hex ht
    generalize Nat.find hex = d at hd1 hdn hdlow hmin
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    -- the arc starting at a
    have hmidlow : ∀ t, 0 < t → t < m + 1 → ¬ lowRun ((a + t) % w.length) := by
      intro t ht0 htd hl
      exact hmin t htd ⟨ht0, by omega, hl⟩
    have hcard : ((Finset.range (m + 1)).filter
        (fun t => 2 ≤ w.getD ((a % w.length + t) % w.length) 0)).card ≤ R := by
      apply HR (a % w.length) (m + 1) hlowa (by omega) (by omega)
      · rw [Nat.mod_add_mod]; exact hdlow
      · intro t ht0 htd
        rw [Nat.mod_add_mod]
        exact hmidlow t ht0 htd
    have hcardeq : ((Finset.range (m + 1)).filter
        (fun t => 2 ≤ w.getD ((a % w.length + t) % w.length) 0)).card =
        ∑ t ∈ Finset.range (m + 1), (if 2 ≤ cycLetter w (a + t) then 1 else 0) := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro t _
      unfold cycLetter
      rw [Nat.mod_add_mod]
    set r : ℕ := ∑ t ∈ Finset.range (m + 1), (if 2 ≤ cycLetter w (a + t) then 1 else 0) with hr
    have hrR : r ≤ R := by rw [← hcardeq]; exact hcard
    -- facts at the endpoints
    have hxa : cycX w a ≤ Bn := by
      have := ((hlow _).mp hlowa).2.2
      rwa [cycX_mod] at this
    have hxe : cycX w (a + (m + 1)) ≤ Bn := by
      have := ((hlow _).mp hdlow).2.2
      rwa [cycX_mod] at this
    have hlastbig : 2 ≤ cycLetter w (a + m) := by
      have h0 := ((hlow _).mp hdlow).2.1
      rw [letter_mod_shift w H.ne] at h0
      have e : a + (m + 1) + w.length - 1 = (a + m) + w.length := by omega
      rw [e] at h0
      rwa [cycLetter_congr w (a + m + w.length) (a + m) (by rw [Nat.add_mod_right])] at h0
    have hmid : ∀ t : ℕ, t < m → 2 ≤ cycLetter w (a + t) → Bn < cycX w (a + t + 1) := by
      intro t htm hbig
      by_contra hle
      push_neg at hle
      apply hmidlow (t + 1) (by omega) (by omega)
      rw [hlow]
      refine ⟨Nat.mod_lt _ hlen, ?_, ?_⟩
      · rw [letter_mod_shift w H.ne]
        have e : a + (t + 1) + w.length - 1 = (a + t) + w.length := by omega
        rw [e, cycLetter_congr w (a + t + w.length) (a + t) (by rw [Nat.add_mod_right])]
        exact hbig
      · rw [cycX_mod]
        have e : a + (t + 1) = a + t + 1 := by ring
        rw [e]; exact hle
    have harc := arc_ineq w H a m r Bn hBn hxa hxe hlastbig hmid hr.symm
    have hr1 : 1 ≤ r := by
      rw [hr, Finset.sum_range_succ]
      simp [hlastbig]
    have hG := hγ r hr1 hrR
    have hrcast : (r : ℝ) = ∑ t ∈ Finset.range (m + 1), (if 2 ≤ cycLetter w (a + t) then (1 : ℝ) else 0) := by
      rw [hr]; push_cast; rfl
    by_cases hdn' : m + 1 = n
    · rw [← hdn', ← hrcast]
      exact lt_of_lt_of_le harc hG
    · have hlt : n - (m + 1) < n := by omega
      have hih := ih (n - (m + 1)) hlt (a + (m + 1)) (by omega) (by omega)
        hdlow
        (by have e : a + (m + 1) + (n - (m + 1)) = a + n := by omega
            rw [e]; exact hlown)
      have hsplit := Finset.sum_range_add (fun t => (if 2 ≤ cycLetter w (a + t) then (1 : ℝ) else 0))
        (m + 1) (n - (m + 1))
      have e : m + 1 + (n - (m + 1)) = n := by omega
      rw [e] at hsplit
      rw [hsplit]
      have hsh : ∑ x ∈ Finset.range (n - (m + 1)),
          (if 2 ≤ cycLetter w (a + (m + 1 + x)) then (1 : ℝ) else 0) =
          ∑ t ∈ Finset.range (n - (m + 1)), (if 2 ≤ cycLetter w (a + (m + 1) + t) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [show a + (m + 1 + t) = a + (m + 1) + t by ring]
      rw [hsh, mul_add, ← hrcast]
      have : ((n : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + ((n - (m + 1) : ℕ) : ℝ) := by
        rw [← Nat.cast_add]; congr 1; omega
      rw [this]
      have h2 := lt_of_lt_of_le harc hG
      linarith

end CycleAux

open CycleAux in
/-- Run dichotomy for an ordinary Syracuse cycle word `w` (`p = |w|`, `h` = number of letters `≥ 2`,
`D = 2 ^ w.sum - 3 ^ p`, `X i = C (w.rotate i) / D` is the cycle state at which `w.rotate i` is read).
A run entry is an index whose cyclically previous letter is `≥ 2`; it is low if `X i ≤ 2 ^ 100 * p ^ 76`.
For `R ≥ 1`: either some arc between consecutive low run entries (start `i`, length `d`, `1 ≤ d ≤ p`,
the end `(i + d) % p` is the next low run entry, possibly `i` itself with `d = p`) contains more than `R`
runs, or `h > (δ - 1) R p / ((δ ^ R - 1) (log₂ (B + 1) + 1 / (2310000 ln 2) + (R - 1) / (B ln 2)))`
with `δ = log₂ 3`, `B = 2 ^ 100 * p ^ 76`. -/
theorem solution (w : List ℕ) (R : ℕ) (hR : 1 ≤ R)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hcycle : ∀ i : ℕ, (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate i))
    (hbaseline : ∀ i : ℕ, 2310000 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hpade : 1 / (2 ^ 100 * (w.length : ℝ) ^ 75) <
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3)
    (lowRun : ℕ → Prop)
    (hlow : ∀ i : ℕ, lowRun i ↔ (i < w.length ∧
      2 ≤ w.getD ((i + w.length - 1) % w.length) 0 ∧
      syracuseAffineConstant (w.rotate i) / (2 ^ w.sum - 3 ^ w.length) ≤ 2 ^ 100 * w.length ^ 76)) :
    (∃ i d : ℕ, lowRun i ∧ 1 ≤ d ∧ d ≤ w.length ∧ lowRun ((i + d) % w.length) ∧
        (∀ t : ℕ, 0 < t → t < d → ¬ lowRun ((i + t) % w.length)) ∧
        R < ((Finset.range d).filter (fun t => 2 ≤ w.getD ((i + t) % w.length) 0)).card) ∨
    ((Real.logb 2 3 - 1) * R * w.length /
        ((Real.logb 2 3 ^ R - 1) *
          (Real.logb 2 ((2 : ℝ) ^ 100 * (w.length : ℝ) ^ 76 + 1) +
            1 / (2310000 * Real.log 2) +
            ((R : ℝ) - 1) / (((2 : ℝ) ^ 100 * (w.length : ℝ) ^ 76) * Real.log 2))) <
      ((w.filter (fun a => 2 ≤ a)).length : ℝ)) := by
  classical
  by_cases hA : ∃ i d : ℕ, lowRun i ∧ 1 ≤ d ∧ d ≤ w.length ∧ lowRun ((i + d) % w.length) ∧
        (∀ t : ℕ, 0 < t → t < d → ¬ lowRun ((i + t) % w.length)) ∧
        R < ((Finset.range d).filter (fun t => 2 ≤ w.getD ((i + t) % w.length) 0)).card
  · exact Or.inl hA
  right
  have HR : ∀ i d : ℕ, lowRun i → 1 ≤ d → d ≤ w.length → lowRun ((i + d) % w.length) →
      (∀ t : ℕ, 0 < t → t < d → ¬ lowRun ((i + t) % w.length)) →
      ((Finset.range d).filter (fun t => 2 ≤ w.getD ((i + t) % w.length) 0)).card ≤ R := by
    intro i d h1 h2 h3 h4 h5
    by_contra hc
    exact hA ⟨i, d, h1, h2, h3, h4, h5, not_le.mp hc⟩
  have hne : w ≠ [] := by
    rintro rfl
    simp at hgap
  have H : CycHyp w := ⟨hne, hpositive, hgap, hcycle, hbaseline⟩
  have hlen : 0 < w.length := List.length_pos_iff.mpr hne
  set Bn : ℕ := 2 ^ 100 * w.length ^ 76 with hBn
  have hBnpos : 0 < Bn := by positivity
  have hlow' : ∀ i, lowRun i ↔
      (i < w.length ∧ 2 ≤ cycLetter w (i + w.length - 1) ∧ cycX w i ≤ Bn) := fun i => hlow i
  obtain ⟨i0, hi0, hi0b, hi0X⟩ := exists_low w H hpade
  have hlowi0 : lowRun i0 := (hlow' i0).mpr ⟨hi0, hi0b, hi0X⟩
  have hδ : 1 < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ := Real.logb 2 3 with hδdef
  have hBnR : (0 : ℝ) < Bn := by exact_mod_cast hBnpos
  set L := Real.logb 2 ((Bn : ℝ) + 1) with hL
  set e0 : ℝ := 1 / (2310000 * Real.log 2) with he0
  set eB : ℝ := 1 / ((Bn : ℝ) * Real.log 2) with heB
  have hL0 : 0 ≤ L := by
    apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) ≤ Bn := by exact_mod_cast hBnpos
    linarith
  have he0' : 0 ≤ e0 := by positivity
  have heB' : 0 ≤ eB := by positivity
  have hQ : ∀ r : ℕ, ((r : ℝ) - 1) / ((Bn : ℝ) * Real.log 2) = ((r : ℝ) - 1) * eB := by
    intro r; rw [heB]; ring
  have hS : ∀ r : ℕ, (δ ^ r - 1) / (δ - 1) = ∑ j ∈ Finset.range r, δ ^ j := by
    intro r; rw [geom_sum_eq hδ.ne']
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set γ : ℝ := (∑ j ∈ Finset.range R, δ ^ j) * (L + e0 + ((R : ℝ) - 1) * eB) / R with hγdef
  have hγ : ∀ r : ℕ, 1 ≤ r → r ≤ R →
      (δ ^ r - 1) / (δ - 1) * (L + e0 + ((r : ℝ) - 1) / ((Bn : ℝ) * Real.log 2)) ≤ γ * r := by
    intro r hr1 hrR
    rw [hS, hQ, hγdef, div_mul_eq_mul_div, le_div_iff₀ hRpos]
    have := gmono δ L e0 eB hδ.le hL0 he0' heB' r R hr1 hrR
    linarith
  have hchain := chain w H R Bn hBnpos lowRun hlow' γ hγ HR w.length i0 hlen le_rfl
    (by rw [Nat.mod_eq_of_lt hi0]; exact hlowi0)
    (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi0]; exact hlowi0)
  -- the count of big letters
  have hcount : ∑ t ∈ Finset.range w.length, (if 2 ≤ cycLetter w (i0 + t) then (1 : ℝ) else 0) =
      ((w.filter (fun a => 2 ≤ a)).length : ℝ) := by
    have hnat : ∑ t ∈ Finset.range w.length, (if 2 ≤ cycLetter w (i0 + t) then 1 else 0) =
        (w.filter (fun a => 2 ≤ a)).length := by
      rw [sum_shift (fun m => if 2 ≤ cycLetter w m then 1 else 0) w.length
        (fun m => by
          try dsimp only
          rw [cycLetter_congr w (m + w.length) m (by rw [Nat.add_mod_right])]) i0]
      rw [count_getD w]
      apply Finset.sum_congr rfl
      intro t ht
      unfold cycLetter
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]
    rw [← hnat]
    push_cast
    rfl
  rw [hcount] at hchain
  -- final algebra
  have hrR : 0 < δ ^ R - 1 := by
    have : 1 < δ ^ R := one_lt_pow₀ hδ (by omega : R ≠ 0)
    linarith
  have hQR : 0 < L + e0 + ((R : ℝ) - 1) / ((Bn : ℝ) * Real.log 2) := by
    rw [hQ]
    have : (0 : ℝ) ≤ (R : ℝ) - 1 := by
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    have he0pos : 0 < e0 := by positivity
    nlinarith [mul_nonneg this heB']
  have hBcast : ((2 : ℝ) ^ 100 * (w.length : ℝ) ^ 76) = (Bn : ℝ) := by
    rw [hBn]; push_cast; ring
  rw [hBcast]
  rw [div_lt_iff₀ (mul_pos hrR hQR)]
  have hp : (w.length : ℝ) < γ * ((w.filter (fun a => 2 ≤ a)).length : ℝ) := hchain
  rw [hγdef, div_mul_eq_mul_div, lt_div_iff₀ hRpos] at hp
  rw [hQ] at hQR ⊢
  have hSR := hS R
  have hGR : (∑ j ∈ Finset.range R, δ ^ j) = (δ ^ R - 1) / (δ - 1) := hSR.symm
  rw [hGR] at hp
  have hδ1 : 0 < δ - 1 := by linarith
  have : (δ - 1) * (R : ℝ) * (w.length : ℝ) <
      (δ ^ R - 1) * (L + e0 + ((R : ℝ) - 1) * eB) * ((w.filter (fun a => 2 ≤ a)).length : ℝ) := by
    have h2 : (w.length : ℝ) * R * (δ - 1) <
        (δ ^ R - 1) * (L + e0 + ((R : ℝ) - 1) * eB) * ((w.filter (fun a => 2 ≤ a)).length : ℝ) := by
      have := mul_lt_mul_of_pos_right hp hδ1
      calc (w.length : ℝ) * R * (δ - 1) < (δ ^ R - 1) / (δ - 1) * (L + e0 + ((R : ℝ) - 1) * eB) *
            ((w.filter (fun a => 2 ≤ a)).length : ℝ) * (δ - 1) := this
        _ = _ := by field_simp
    linarith
  linarith

end
