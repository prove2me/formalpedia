-- Prove2me | solution 1 for syracuse_effective_local_charge
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:46:37.407965+00:00
-- url     : https://prove2.me/submissions/f86cd74e-26c0-4abb-8547-a1e1547fdf97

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

/-- Brox's minimax lemma specialized to runs: positive row counts `a i`, positive drifts `b i`,
`c > 0`, `δ = 1 + c`. -/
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

/-- The case `δ = log₂ 3`, `c = δ - 1`: a run index `j` such that every cyclic partial sum starting
at `j` satisfies `-a j + S ≤ max 0 Δ - (δ - 1)/(δ ^ r - 1) * N`. -/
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
/-- Effective local charge (Brox compression), word form.  `w` is realized from the odd state
`x₀` for `x ↦ (3x + k) / 2 ^ v₂(3x + k)` (`k` odd) in the prefix encoding, ends at `y`, has exactly
`r` letters `≥ 2` and its last letter is `≥ 2` (so it consists of `r` complete runs).  With
`δ = log₂ 3`, `N = |w|`, `Δ = w.sum - δ N` and `y ≤ k B`:
`(δ - 1) / (δ ^ r - 1) * N < log₂ (k (B + 1)) + max 0 Δ`. -/
theorem solution (k x₀ y r : ℕ) (B : ℝ) (w : List ℕ)
    (hk : Odd k) (hx : Odd x₀)
    (hreal : ∀ i < w.length, ∃ z : ℕ, Odd z ∧
      2 ^ (w.take (i + 1)).sum * z =
        3 ^ (w.take (i + 1)).length * x₀ + k * syracuseAffineConstant (w.take (i + 1)))
    (hy : 2 ^ w.sum * y = 3 ^ w.length * x₀ + k * syracuseAffineConstant w)
    (hlast : ∃ b, w.getLast? = some b ∧ 2 ≤ b)
    (hr : (w.filter (fun a => 2 ≤ a)).length = r)
    (hyB : (y : ℝ) ≤ (k : ℝ) * B) :
    (Real.logb 2 3 - 1) / (Real.logb 2 3 ^ r - 1) * (w.length : ℝ) <
      Real.logb 2 ((k : ℝ) * (B + 1)) +
        max 0 ((w.sum : ℝ) - Real.logb 2 3 * (w.length : ℝ)) := by
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk
  have hkpos : 0 < k := by omega
  -- 1. the arc
  obtain ⟨y', harc⟩ := arc_exists k w x₀ (syRun_of_prefix k w x₀ hreal)
  have hy' : y' = y := by
    have h1 := realizesArc_affine harc
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ w.sum) (h1.trans hy.symm)
  subst hy'
  have hpos := arc_pos_letters k hk w x₀ y' harc hx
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
  obtain ⟨z, h1, h2⟩ := arc_append k _ _ x₀ y' harc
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
  have hsr : SyRun k z u := arc_to_syRun k u z y' h2
  rw [hform] at hsr
  obtain ⟨_, _, _, _, _, _, hd, _⟩ :=
    syRun_run_entry k z ((L[j]).1 - 1) ((L[j]).2 + 1) _ hk (by omega) hsr
  have h2a : 2 ^ (L[j]).1 ≤ z + k := by
    have e : (L[j]).1 - 1 + 1 = (L[j]).1 := by omega
    rw [e] at hd
    exact Nat.le_of_dvd hzk hd
  have haff := realizesArc_affine h2
  have hupos := arc_pos_letters k hk u z y' h2 hz
  have hubig : ∃ a ∈ u, 2 ≤ a := ⟨(L[j]).2 + 1, by rw [hform]; simp, by omega⟩
  have hgap := affine_gap_strict u hupos hubig
  have hnat : 3 ^ u.length * (z + k) < 2 ^ u.sum * (y' + k) := by
    have h3 := Nat.mul_lt_mul_of_pos_left hgap hkpos
    nlinarith [haff, h3]
  have hnatle : 3 ^ u.length * 2 ^ (L[j]).1 < 2 ^ u.sum * (y' + k) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ h2a) hnat
  have hreal' : ((3 : ℝ) ^ u.length * 2 ^ (L[j]).1) < 2 ^ u.sum * ((y' : ℝ) + k) := by
    exact_mod_cast hnatle
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hreal'
  have hyk : 0 < (y' : ℝ) + k := by positivity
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
  have hlogy : Real.logb 2 ((y' : ℝ) + k) ≤ Real.logb 2 ((k : ℝ) * (B + 1)) := by
    apply Real.logb_le_logb_of_le (by norm_num) hyk
    nlinarith
  rw [← hlen_u, ← hsum_u] at hm hKN
  rw [← hwlen, ← hwsum] at hm hKNtot
  rw [← hδ] at hlog
  linarith

end
