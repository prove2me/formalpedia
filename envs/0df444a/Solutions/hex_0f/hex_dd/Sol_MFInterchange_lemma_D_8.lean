-- Prove2me | solution 1 for MFInterchange.lemma_D_8
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:13:30.380622+00:00
-- url     : https://prove2.me/submissions/99798824-0e12-4a64-a850-c1dbcdabafed

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_f6.hex_bb.Thm_MFInterchange_lemma_D8_localmax_unique
import Theorems.hex_b0.hex_1a.Thm_MFInterchange_lemma_D8_superlevel_chain
import Theorems.hex_05.hex_ee.Thm_MFInterchange_lemma_D8_rounding_exists
import Theorems.hex_f3.hex_09.Thm_MFInterchange_lemma_D8_box_path

open Matrix Filter Topology

namespace D8Aux
open MFInterchange

/-! ### Walks -/

theorem rtg_of_walk {α : Type*} (R : α → α → Prop) (ℓ : ℕ) (η : ℕ → α)
    (h : ∀ j < ℓ, R (η j) (η (j + 1))) : Relation.ReflTransGen R (η 0) (η ℓ) := by
  induction ℓ with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact (ih fun j hj => h j (by omega)).tail (h k (by omega))

theorem walk_of_rtg {α : Type*} (R : α → α → Prop) (P : α → Prop) {a b : α} (ha : P a)
    (h : Relation.ReflTransGen (fun x y => P x ∧ P y ∧ R x y) a b) :
    ∃ (ℓ : ℕ) (η : ℕ → α), η 0 = a ∧ η ℓ = b ∧ (∀ j < ℓ, R (η j) (η (j + 1))) ∧
      ∀ j ≤ ℓ, P (η j) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, by simp, fun _ _ => ha⟩
  | @tail b c _ hbc ih =>
    obtain ⟨ℓ, η, h0, hl, hR, hP⟩ := ih
    refine ⟨ℓ + 1, fun k => if k ≤ ℓ then η k else c, by simp [h0], by simp, ?_, ?_⟩
    · intro j hj
      by_cases hjl : j + 1 ≤ ℓ
      · simp only [hjl, (by omega : j ≤ ℓ), if_true]; exact hR j hjl
      · have hj' : j = ℓ := by omega
        subst hj'
        simp only [le_refl, if_true, (by omega : ¬ j + 1 ≤ j), if_false, hl]
        exact hbc.2.2
    · intro j hj
      by_cases hjl : j ≤ ℓ
      · simp only [hjl, if_true]; exact hP j hjl
      · simp only [hjl, if_false]; exact hbc.2.1

/-- Shortcutting a walk at a repeated vertex. -/
theorem walk_shortcut {α : Type*} (R : α → α → Prop) (P : α → Prop) {a b : α} (ℓ : ℕ)
    (η : ℕ → α) (h0 : η 0 = a) (hl : η ℓ = b) (hR : ∀ j < ℓ, R (η j) (η (j + 1)))
    (hP : ∀ j ≤ ℓ, P (η j)) (i j : ℕ) (hij : i < j) (hj : j ≤ ℓ) (he : η i = η j) :
    ∃ η' : ℕ → α, η' 0 = a ∧ η' (ℓ - (j - i)) = b ∧
      (∀ k < ℓ - (j - i), R (η' k) (η' (k + 1))) ∧ ∀ k ≤ ℓ - (j - i), P (η' k) := by
  refine ⟨fun k => if k ≤ i then η k else η (k + (j - i)), ?_, ?_, ?_, ?_⟩
  · simp [h0]
  · by_cases hi : ℓ - (j - i) ≤ i
    · have : ℓ - (j - i) = i := by omega
      rw [this]; simp only [le_refl, if_true]; rw [he, show j = ℓ by omega, hl]
    · simp only [hi, if_false]; rw [show ℓ - (j - i) + (j - i) = ℓ by omega, hl]
  · intro k hk
    by_cases hki : k + 1 ≤ i
    · simp only [hki, (by omega : k ≤ i), if_true]; exact hR k (by omega)
    · by_cases hk' : k = i
      · subst hk'
        simp only [le_refl, if_true, hki, if_false, he]
        rw [show k + 1 + (j - k) = j + 1 by omega]
        exact hR j (by omega)
      · have hk2 : ¬ k ≤ i := by omega
        simp only [hk2, hki, if_false]
        rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega]
        exact hR _ (by omega)
  · intro k hk
    by_cases hki : k ≤ i
    · simp only [hki, if_true]; exact hP k (by omega)
    · simp only [hki, if_false]; exact hP _ (by omega)

/-- A walk can be replaced by a simple walk with the same endpoints whose vertices still satisfy
`P` (take a walk of minimal length). -/
theorem simple_walk {α : Type*} (R : α → α → Prop) (P : α → Prop) {a b : α}
    (h : ∃ (ℓ : ℕ) (η : ℕ → α), η 0 = a ∧ η ℓ = b ∧ (∀ j < ℓ, R (η j) (η (j + 1))) ∧
      ∀ j ≤ ℓ, P (η j)) :
    ∃ (ℓ : ℕ) (η : ℕ → α), η 0 = a ∧ η ℓ = b ∧ (∀ j < ℓ, R (η j) (η (j + 1))) ∧
      (∀ i ≤ ℓ, ∀ j ≤ ℓ, η i = η j → i = j) ∧ ∀ j ≤ ℓ, P (η j) := by
  classical
  let Q : ℕ → Prop := fun ℓ => ∃ η : ℕ → α, η 0 = a ∧ η ℓ = b ∧
    (∀ j < ℓ, R (η j) (η (j + 1))) ∧ ∀ j ≤ ℓ, P (η j)
  have hQ : ∃ ℓ, Q ℓ := h
  obtain ⟨η, h0, hl, hR, hP⟩ := Nat.find_spec hQ
  refine ⟨Nat.find hQ, η, h0, hl, hR, ?_, hP⟩
  intro i hi j hj he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hij
  · obtain ⟨η', h'⟩ := walk_shortcut R P _ η h0 hl hR hP i j hij hj he
    exact Nat.find_min hQ (by omega : Nat.find hQ - (j - i) < Nat.find hQ) ⟨η', h'⟩
  · obtain ⟨η', h'⟩ := walk_shortcut R P _ η h0 hl hR hP j i hij hi he.symm
    exact Nat.find_min hQ (by omega : Nat.find hQ - (i - j) < Nat.find hQ) ⟨η', h'⟩


theorem negMulLog_le_one' (x : ℝ) (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  rcases hx.lt_or_eq with h | h
  · have := Real.one_sub_inv_le_log_of_pos h
    have h2 : x * (1 - x⁻¹) = x - 1 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left this h.le
    simp only [Real.negMulLog]
    nlinarith
  · subst h; simp

/-- `φ(b) − φ(a) ≤ φ(b − a)` for `0 ≤ a ≤ b`. -/
theorem negMulLog_sub_le_up (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.negMulLog b - Real.negMulLog a ≤ Real.negMulLog (b - a) := by
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hab.lt_or_eq with hab' | hab'
    · have ht : 0 < b - a := by linarith
      have hb : 0 < b := by linarith
      have h1 : Real.log a ≤ Real.log b := Real.log_le_log ha' hab
      have h2 : Real.log (b - a) ≤ Real.log b := Real.log_le_log ht (by linarith)
      simp only [Real.negMulLog]
      have e : b = a + (b - a) := by ring
      have := mul_le_mul_of_nonneg_left h1 ha
      have := mul_le_mul_of_nonneg_left h2 ht.le
      nlinarith
    · subst hab'; simp
  · subst ha'; simp

/-- `φ(a) − φ(b) ≤ b − a` for `0 ≤ a ≤ b ≤ 1`. -/
theorem negMulLog_sub_le_down (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    Real.negMulLog a - Real.negMulLog b ≤ b - a := by
  rcases ha.lt_or_eq with ha' | ha'
  · have hb : 0 < b := by linarith
    have hlb : Real.log b ≤ 0 := Real.log_nonpos hb.le hb1
    have hq : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hdiv : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb.ne' ha'.ne'
    have h3 : a * (b / a - 1) = b - a := by field_simp
    simp only [Real.negMulLog]
    have := mul_le_mul_of_nonneg_left hq ha'.le
    have h4 : (Real.log b) * (b - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlb (by linarith)
    nlinarith
  · subst ha'
    simp only [Real.negMulLog_zero, zero_sub]
    have := Real.negMulLog_nonneg (by linarith : 0 ≤ b) hb1
    linarith

/-- `φ(t) ≤ t log n + 1/n` for `t ≥ 0`, `n > 0`. -/
theorem negMulLog_le_log (t : ℝ) (ht : 0 ≤ t) (n : ℝ) (hn : 0 < n) :
    Real.negMulLog t ≤ t * Real.log n + 1 / n := by
  rcases ht.lt_or_eq with ht' | ht'
  · have h1 := negMulLog_le_one' (t * n) (by positivity)
    have e : Real.negMulLog t = t * Real.log n + Real.negMulLog (t * n) / n := by
      simp only [Real.negMulLog]
      rw [Real.log_mul ht'.ne' hn.ne']
      field_simp
      ring
    rw [e]
    gcongr
  · subst ht'; simp; positivity

/-- One-coordinate modulus: for `a, b ∈ [0,1]`,
`φ(b) − φ(a) ≤ |a − b| log n + |a − b| + 1/n`. -/
theorem negMulLog_mod (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (_hb1 : b ≤ 1)
    (n : ℝ) (hn : 0 < n) (hlog : 0 ≤ Real.log n) :
    Real.negMulLog b - Real.negMulLog a ≤ |a - b| * Real.log n + |a - b| + 1 / n := by
  rcases le_total a b with hab | hab
  · have h1 := negMulLog_sub_le_up a b ha hab
    have h2 := negMulLog_le_log (b - a) (by linarith) n hn
    rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ b - a)]
    linarith
  · have h1 := negMulLog_sub_le_down b a hb hab ha1
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
    have : 0 ≤ (a - b) * Real.log n := mul_nonneg (by linarith) hlog
    have : 0 < 1 / n := by positivity
    linarith

/-- Modulus of continuity of `F_β` on `[0,1]^d`. -/
theorem Fβ_mod {d : ℕ} (β : ℝ) (hβ : 0 ≤ β) (x y : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (n : ℝ) (hn : 0 < n) (hlog : 0 ≤ Real.log n) :
    Fβ β y - Fβ β x ≤ (∑ i, |x i - y i|) * (Real.log n + 1 + β) + d / n := by
  have hq : ∀ i, β / 2 * (y i ^ 2 - x i ^ 2) ≤ β * |x i - y i| := by
    intro i
    have h1 : y i ^ 2 - x i ^ 2 = (y i - x i) * (y i + x i) := by ring
    have h2 : (y i - x i) * (y i + x i) ≤ |x i - y i| * 2 := by
      rw [abs_sub_comm]
      calc (y i - x i) * (y i + x i) ≤ |y i - x i| * |y i + x i| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |y i - x i| * 2 := by
            gcongr
            rw [abs_of_nonneg (by linarith [hx i, hy i])]; linarith [hx i, hy i]
    rw [h1]
    nlinarith
  have he : ∀ i, Real.negMulLog (y i) - Real.negMulLog (x i) ≤
      |x i - y i| * Real.log n + |x i - y i| + 1 / n := fun i =>
    negMulLog_mod (x i) (y i) (hx i).1 (hx i).2 (hy i).1 (hy i).2 n hn hlog
  have e : Fβ β y - Fβ β x = ∑ i, (β / 2 * (y i ^ 2 - x i ^ 2) +
      (Real.negMulLog (y i) - Real.negMulLog (x i))) := by
    simp only [Fβ, entropy, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [e]
  calc ∑ i, (β / 2 * (y i ^ 2 - x i ^ 2) + (Real.negMulLog (y i) - Real.negMulLog (x i)))
      ≤ ∑ i, (|x i - y i| * (Real.log n + 1 + β) + 1 / n) := by
        apply Finset.sum_le_sum; intro i _; have := hq i; have := he i; nlinarith
    _ = (∑ i, |x i - y i|) * (Real.log n + 1 + β) + d / n := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp [div_eq_mul_inv]


theorem card_eq_sum_rowLen {d n : ℕ} (lam : Omega d n) :
    ∑ i : Fin d, lam.val.rowLen i = n := by
  refine Eq.trans ?_ lam.property.1
  rw [Fin.sum_univ_eq_sum_range (fun i => lam.val.rowLen i)]
  change _ = lam.val.cells.card
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : ℕ × ℕ => c.1) (t := Finset.range d)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [YoungDiagram.rowLen_eq_card]
    rfl
  · intro c hc
    have := YoungDiagram.mem_iff_lt_colLen.mp
      (lam.val.up_left_mem (le_refl c.1) (Nat.zero_le c.2) hc)
    exact Finset.mem_range.mpr (this.trans_le lam.property.2)

theorem sum_rows {d n : ℕ} (lam : Omega d n) : ∑ i : Fin d, (rows lam i : ℝ) = n := by
  have := card_eq_sum_rowLen lam
  have h2 : ((∑ i : Fin d, lam.val.rowLen i : ℕ) : ℝ) = n := by exact_mod_cast this
  rw [← h2]; push_cast; rfl

theorem rows_anti {d n : ℕ} (lam : Omega d n) : Antitone (rows lam) := by
  intro i j hij
  exact lam.val.rowLen_anti i j hij

theorem xOf_mem {d n : ℕ} (hn : 0 < n) (lam : Omega d n) : xOf lam ∈ orderedSimplex d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [xOf]
    gcongr
    exact_mod_cast rows_anti lam hij
  · intro i; simp only [xOf]; positivity
  · simp only [xOf]; rw [← Finset.sum_div, sum_rows]; field_simp

/-- Counting through the multiset equality of `IsRounding`. -/
theorem rounding_count {d n : ℕ} {x : Fin d → ℝ} {lam : Omega d n} (h : IsRounding n x lam)
    (c : ℝ) :
    (Finset.univ.filter fun i => c < (rows lam i : ℝ)).card =
      (Finset.univ.filter fun i => c < ((Rhat n x i : ℤ) : ℝ)).card := by
  have := congrArg (Multiset.countP fun z : ℤ => c < (z : ℝ)) h
  simp only [Multiset.countP_map] at this
  rw [Finset.card_def, Finset.card_def, Finset.filter_val, Finset.filter_val,
    ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
  simpa [Multiset.countP_eq_card_filter] using this

theorem Rhat_sum {d n : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : ∑ i, Rhat n x i = n := by
  set A : Fin d → ℤ := fun k => if (k : ℕ) + 1 < d then ⌊(n : ℝ) * x k⌋ else 0 with hA
  have hl : ∀ i : Fin d, Rhat n x i = A i +
      (if i = ⟨d - 1, by omega⟩ then ((n : ℤ) - ∑ k, A k) else 0) := by
    intro i
    simp only [Rhat, hA]
    have := i.isLt
    by_cases h : (i : ℕ) + 1 < d
    · have : i ≠ ⟨d - 1, by omega⟩ := fun e => by rw [e] at h; simp at h; omega
      simp [h, this]
    · have : i = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
      have h2 : ¬ d - 1 + 1 < d := by omega
      simp only [this, if_true]
      rw [if_neg h2, if_neg h2, zero_add]
  rw [Finset.sum_congr rfl fun i _ => hl i, Finset.sum_add_distrib]
  simp

theorem Rhat_gt {d n : ℕ} {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) (i j : Fin d)
    (hij : i ≤ j) : (n : ℝ) * x j - 1 < ((Rhat n x i : ℤ) : ℝ) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases h : (i : ℕ) + 1 < d
  · simp only [Rhat, h, if_true]
    have h1 := Int.lt_floor_add_one ((n : ℝ) * x i)
    have h2 : (n : ℝ) * x j ≤ n * x i := mul_le_mul_of_nonneg_left (hx.1 hij) hn
    linarith
  · have hji : j = i := Fin.ext (by have := j.isLt; have := Fin.le_def.mp hij; omega)
    subst hji
    simp only [Rhat, h, if_false]
    push_cast
    have hk : ∀ k : Fin d, (((if (k : ℕ) + 1 < d then ⌊(n : ℝ) * x k⌋ else 0 : ℤ)) : ℝ) ≤
        n * x k - (if k = j then n * x k else 0) := by
      intro k
      by_cases hk : (k : ℕ) + 1 < d
      · have : k ≠ j := fun e => by rw [e] at hk; exact h hk
        simp only [hk, if_true, this, if_false, sub_zero]
        exact Int.floor_le _
      · have : k = j := Fin.ext (by have := k.isLt; have := j.isLt; omega)
        subst this
        simp [h]
    have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx.2.2, Finset.sum_ite_eq'] at hs
    simp only [Finset.mem_univ, if_true] at hs
    push_cast at hs
    linarith

theorem rounding_lower {d n : ℕ} {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) {lam : Omega d n}
    (h : IsRounding n x lam) (j : Fin d) : (n : ℝ) * x j - 1 < rows lam j := by
  by_contra H
  push Not at H
  have hc := rounding_count h ((n : ℝ) * x j - 1)
  have h1 : (Finset.univ.filter fun i => (n : ℝ) * x j - 1 < (rows lam i : ℝ)) ⊆
      Finset.Iio j := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_Iio]
    by_contra hij
    push Not at hij
    have : (rows lam i : ℝ) ≤ rows lam j := by exact_mod_cast rows_anti lam hij
    linarith
  have h2 : Finset.Iic j ⊆
      (Finset.univ.filter fun i => (n : ℝ) * x j - 1 < ((Rhat n x i : ℤ) : ℝ)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Rhat_gt hx i j (Finset.mem_Iic.mp hi)
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  simp only [Fin.card_Iio, Fin.card_Iic] at c1 c2
  omega

theorem rounding_sum {d n : ℕ} {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) (lam : Omega d n) : ∑ i, (rows lam i : ℝ) = ∑ i, (n : ℝ) * x i := by
  rw [← Finset.mul_sum, hx.2.2, mul_one]
  exact sum_rows lam

/-- The rounding is `ℓ¹`-close: `∑_j |λ_j − n x_j| ≤ 2d`. -/
theorem rounding_l1 {d n : ℕ} {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) {lam : Omega d n}
    (h : IsRounding n x lam) : ∑ j, |(rows lam j : ℝ) - n * x j| ≤ 2 * d := by
  have hs := rounding_sum hx lam
  have hl := rounding_lower hx h
  have e : ∀ j, |(rows lam j : ℝ) - n * x j| ≤
      2 * max (n * x j - rows lam j) 0 + ((rows lam j : ℝ) - n * x j) := by
    intro j
    rcases le_total (rows lam j : ℝ) (n * x j) with h' | h'
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; linarith
  calc ∑ j, |(rows lam j : ℝ) - n * x j|
      ≤ ∑ j, (2 * max (n * x j - rows lam j) 0 + ((rows lam j : ℝ) - n * x j)) :=
        Finset.sum_le_sum fun j _ => e j
    _ = ∑ j, 2 * max (n * x j - rows lam j) 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, sub_self, add_zero]
    _ ≤ ∑ _j : Fin d, (2 : ℝ) := by
        apply Finset.sum_le_sum; intro j _
        have := hl j
        have : max (n * x j - rows lam j) 0 ≤ 1 := max_le (by linarith) (by norm_num)
        linarith
    _ = 2 * d := by simp; ring


/-- The lattice `ℓ¹` distance `∑_j |μ_j − n y_j|`. -/
noncomputable def ldist {d n : ℕ} (μ : Omega d n) (y : Fin d → ℝ) : ℝ :=
  ∑ j, |(rows μ j : ℝ) - n * y j|

theorem rows_le {d n : ℕ} (μ : Omega d n) (i : Fin d) : (rows μ i : ℝ) ≤ n := by
  rw [← sum_rows μ]
  exact Finset.single_le_sum (fun j _ => Nat.cast_nonneg (rows μ j)) (Finset.mem_univ i)

theorem simplex_le_one {d : ℕ} {y : Fin d → ℝ} (hy : y ∈ orderedSimplex d) (i : Fin d) :
    y i ≤ 1 := by
  rw [← hy.2.2]; exact Finset.single_le_sum (fun j _ => hy.2.1 j) (Finset.mem_univ i)

theorem good_of_ldist {d n : ℕ} (β : ℝ) (hβ : 0 ≤ β) (hn : 1 ≤ n) {y : Fin d → ℝ}
    (hy : y ∈ orderedSimplex d) (η : Omega d n) (D : ℝ) (h : ldist η y ≤ D) :
    Fβ β y - (D * Real.log n + D * (1 + β) + d) / n ≤ Fβ β (xOf η) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hx : ∀ i, 0 ≤ xOf η i ∧ xOf η i ≤ 1 := fun i => by
    refine ⟨by simp only [xOf]; positivity, ?_⟩
    simp only [xOf]; rw [div_le_one hn']; exact rows_le η i
  have hyb : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i => ⟨hy.2.1 i, simplex_le_one hy i⟩
  have hm := Fβ_mod β hβ (xOf η) y hx hyb n hn' hlog
  have he : ∑ i, |xOf η i - y i| = ldist η y / n := by
    simp only [ldist, xOf, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [← abs_of_pos hn', ← abs_div, abs_of_pos hn']
    congr 1; field_simp
  rw [he] at hm
  have h2 : ldist η y / n * (Real.log n + 1 + β) ≤ D / n * (Real.log n + 1 + β) := by
    gcongr
  have h3 : D / n * (Real.log n + 1 + β) + d / n = (D * Real.log n + D * (1 + β) + d) / n := by
    field_simp; ring
  linarith

theorem ldist_box {d n : ℕ} {μ μ' η : Omega d n} (y : Fin d → ℝ)
    (hbox : ∀ i, min (rows μ i) (rows μ' i) ≤ rows η i ∧ rows η i ≤ max (rows μ i) (rows μ' i)) :
    ldist η y ≤ ldist μ y + ldist μ' y := by
  simp only [ldist, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  obtain ⟨h1, h2⟩ := hbox i
  rcases le_total (rows μ i) (rows μ' i) with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    have a1 : (rows μ i : ℝ) ≤ rows η i := by exact_mod_cast h1
    have a2 : (rows η i : ℝ) ≤ rows μ' i := by exact_mod_cast h2
    rw [abs_le]; constructor <;>
    · have := le_abs_self ((rows μ i : ℝ) - n * y i)
      have := neg_abs_le ((rows μ i : ℝ) - n * y i)
      have := le_abs_self ((rows μ' i : ℝ) - n * y i)
      have := neg_abs_le ((rows μ' i : ℝ) - n * y i)
      linarith
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    have a1 : (rows μ' i : ℝ) ≤ rows η i := by exact_mod_cast h1
    have a2 : (rows η i : ℝ) ≤ rows μ i := by exact_mod_cast h2
    rw [abs_le]; constructor <;>
    · have := le_abs_self ((rows μ i : ℝ) - n * y i)
      have := neg_abs_le ((rows μ i : ℝ) - n * y i)
      have := le_abs_self ((rows μ' i : ℝ) - n * y i)
      have := neg_abs_le ((rows μ' i : ℝ) - n * y i)
      linarith

theorem ldist_shift {d n : ℕ} (μ : Omega d n) (a b : Fin d → ℝ) :
    ldist μ a ≤ ldist μ b + n * ∑ j, |a j - b j| := by
  simp only [ldist, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  have e : (rows μ i : ℝ) - n * a i = ((rows μ i : ℝ) - n * b i) + (n * (b i - a i)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, Nat.abs_cast, abs_sub_comm (b i) (a i)]

theorem ldist_self {d n : ℕ} (hn : 0 < n) (μ : Omega d n) : ldist μ (xOf μ) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [ldist, xOf, mul_div_cancel₀ _ hn']

section Glue

variable {d : ℕ} (β : ℝ) (n : ℕ) (lam : Omega d n) (C : ℝ)

/-- The admissible diagrams. -/
def good (η : Omega d n) : Prop :=
  Fβ β (xOf lam) - (7 * ((d : ℝ) - 1) * Real.log n + C) / n ≤ Fβ β (xOf η)

/-- One-box moves between admissible diagrams. -/
def Rl (a b : Omega d n) : Prop := good β n lam C a ∧ good β n lam C b ∧ Adj a b

end Glue

theorem good_of_close {d n : ℕ} (β : ℝ) (hβ : 0 ≤ β) (hn : 1 ≤ n)
    (lam : Omega d n) {y : Fin d → ℝ} (hy : y ∈ orderedSimplex d)
    (hF : Fβ β (xOf lam) - 1 / n < Fβ β y) (η : Omega d n)
    (h : ldist η y ≤ 7 * ((d : ℝ) - 1)) :
    good β n lam (7 * ((d : ℝ) - 1) * (1 + β) + d + 1) η := by
  have := good_of_ldist β hβ hn hy η _ h
  unfold good
  have e : (7 * ((d : ℝ) - 1) * Real.log n + (7 * ((d : ℝ) - 1) * (1 + β) + d + 1)) / n =
      1 / n + (7 * ((d : ℝ) - 1) * Real.log n + 7 * ((d : ℝ) - 1) * (1 + β) + d) / n := by
    ring
  rw [e]
  linarith

theorem seg {d n : ℕ} (β : ℝ) (hβ : 0 ≤ β) (hn : 1 ≤ n)
    (lam : Omega d n) {y : Fin d → ℝ} (hy : y ∈ orderedSimplex d)
    (hF : Fβ β (xOf lam) - 1 / n < Fβ β y) (μ μ' : Omega d n)
    (h : ldist μ y + ldist μ' y ≤ 7 * ((d : ℝ) - 1)) :
    Relation.ReflTransGen (Rl β n lam (7 * ((d : ℝ) - 1) * (1 + β) + d + 1)) μ μ' := by
  obtain ⟨ℓ, η, h0, hl, hleg, hbox⟩ := lemma_D8_box_path μ μ'
  have hg : ∀ j ≤ ℓ, good β n lam (7 * ((d : ℝ) - 1) * (1 + β) + d + 1) (η j) := fun j hj =>
    good_of_close β hβ hn lam hy hF (η j) ((ldist_box y (hbox j hj)).trans h)
  rw [← h0, ← hl]
  exact rtg_of_walk _ ℓ η fun j hj => ⟨hg j hj.le, hg (j + 1) hj, hleg j hj⟩


theorem chain_lemma {d n : ℕ} (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) (hn : 1 ≤ n)
    (lam : Omega d n) (z : Fin d → ℝ)
    (hz : Relation.ReflTransGen (fun a b : Fin d → ℝ => a ∈ orderedSimplex d ∧
      b ∈ orderedSimplex d ∧ Fβ β (xOf lam) - 1 / n < Fβ β a ∧
      Fβ β (xOf lam) - 1 / n < Fβ β b ∧ ∑ j, |a j - b j| < 1 / n) (xOf lam) z) :
    ∀ μ : Omega d n, IsRounding n z μ →
      Relation.ReflTransGen (Rl β n lam (7 * ((d : ℝ) - 1) * (1 + β) + d + 1)) lam μ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction hz with
  | refl =>
    intro μ hμ
    have hx := xOf_mem (by omega) lam
    have hpos : (0 : ℝ) < 1 / n := by positivity
    apply seg β hβ hn lam hx (by linarith)
    rw [ldist_self (by omega)]
    have := rounding_l1 hx hμ
    simp only [ldist]
    linarith
  | @tail a b _ hab ih =>
    intro μ hμ
    obtain ⟨ha, hb, hFa, _, hd1⟩ := hab
    obtain ⟨μa, hμa⟩ := lemma_D8_rounding_exists d n a ha
    refine (ih μa hμa).trans (seg β hβ hn lam ha hFa μa μ ?_)
    have h1 := rounding_l1 ha hμa
    have h2 := rounding_l1 hb hμ
    have h3 := ldist_shift μ a b
    have h4 : (n : ℝ) * ∑ j, |a j - b j| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hd1.le hn'.le
      rwa [mul_one_div_cancel hn'.ne'] at this
    simp only [ldist] at h3 ⊢
    linarith

end D8Aux






open MFInterchange D8Aux

theorem solution (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) (hreg : β < βmin d ∨ (d : ℝ) < β)
    (m : Fin d → ℝ) (hm : m ∈ localMaxSet d β) :
    ∃ C : ℝ, ∀ n : ℕ, 14 * (d - 1) ≤ n → ∃ lamm : Omega d n, IsRounding n m lamm ∧
      ∀ lam : Omega d n, ∃ (ℓ : ℕ) (η : ℕ → Omega d n), η 0 = lam ∧ η ℓ = lamm ∧
        IsLegalPath η ℓ ∧ (∀ i ≤ ℓ, ∀ j ≤ ℓ, η i = η j → i = j) ∧
        ∀ j ≤ ℓ, Fβ β (xOf lam) - (7 * ((d : ℝ) - 1) * Real.log n + C) / n ≤ Fβ β (xOf (η j)) := by
  refine ⟨7 * ((d : ℝ) - 1) * (1 + β) + d + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨lamm, hlamm⟩ := lemma_D8_rounding_exists d n m hm.1
  refine ⟨lamm, hlamm, fun lam => ?_⟩
  have huniq : ∀ p ∈ localMaxSet d β, p = m := fun p hp =>
    lemma_D8_localmax_unique d hd β hβ hreg p m hp hm
  have hch := lemma_D8_superlevel_chain d β m huniq (xOf lam) (xOf_mem (by omega) lam)
    (1 / n) (1 / n) (by positivity) (by positivity)
  have hrt := chain_lemma hd β hβ.le hn1 lam m hch lamm hlamm
  have hgl : good β n lam (7 * ((d : ℝ) - 1) * (1 + β) + d + 1) lam := by
    unfold good
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have : 0 ≤ (7 * ((d : ℝ) - 1) * Real.log n + (7 * ((d : ℝ) - 1) * (1 + β) + d + 1)) / n := by
      apply div_nonneg _ hn'.le
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 7 * ((d : ℝ) - 1)) hlog
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 7 * ((d : ℝ) - 1)) (by linarith : (0 : ℝ) ≤ 1 + β)
      linarith
    linarith
  obtain ⟨ℓ, η, h0, hl, hR, hinj, hP⟩ := simple_walk _ _ (walk_of_rtg Adj _ hgl hrt)
  exact ⟨ℓ, η, h0, hl, hR, hinj, hP⟩
