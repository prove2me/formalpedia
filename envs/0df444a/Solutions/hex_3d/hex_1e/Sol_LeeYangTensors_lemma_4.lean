-- Prove2me | solution 1 for LeeYangTensors.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:38:43.558051+00:00
-- url     : https://prove2.me/submissions/d9cee3f3-ed42-4b41-b677-7b4cc84699d1

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

open LeeYangTensors
open scoped ComplexOrder

namespace LY4

def consEquiv2 (k : ℕ) : Fin 2 × (Fin k → Fin 2) ≃ (Fin (k + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp
  right_inv v := by
    simp

lemma genPoly_cons {k : ℕ} (ψ : Tensor (k + 1)) (z : Fin (k + 1) → ℂ) :
    genPoly ψ z = genPoly (slice ψ 0) (Fin.tail z) + z 0 * genPoly (slice ψ 1) (Fin.tail z) := by
  unfold genPoly slice
  rw [← (consEquiv2 k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [if_neg (by decide), one_mul]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, if_true]
    ring

lemma genPoly_const_mul {k : ℕ} (a : ℂ) (φ : Tensor k) (z : Fin k → ℂ) :
    genPoly (fun x => a * φ x) z = a * genPoly φ z := by
  unfold genPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma asano {a b c d : ℂ} {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h : ∀ z1 z2 : ℂ, ‖z1‖ < r1 → ‖z2‖ < r2 → a + z1 * b + z2 * c + z1 * z2 * d ≠ 0) :
    r1 * r2 * ‖d‖ ≤ ‖a‖ := by
  -- for fixed `z₂`, the affine function of `z₁` has no zero in `|z₁| < r₁`
  have h1 : ∀ z2 : ℂ, ‖z2‖ < r2 → r1 * ‖b + z2 * d‖ ≤ ‖a + z2 * c‖ := by
    intro z2 hz2
    by_contra hlt
    push Not at hlt
    have hne : b + z2 * d ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg _))
    set z1 : ℂ := -(a + z2 * c) / (b + z2 * d) with hz1
    have hz1n : ‖z1‖ < r1 := by
      rw [hz1, norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hne)]
      linarith
    apply h z1 z2 hz1n hz2
    rw [hz1]
    field_simp
    ring
  have h2 : ∀ z1 : ℂ, ‖z1‖ < r1 → r2 * ‖c + z1 * d‖ ≤ ‖a + z1 * b‖ := by
    intro z1 hz1
    by_contra hlt
    push Not at hlt
    have hne : c + z1 * d ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg _))
    set z2 : ℂ := -(a + z1 * b) / (c + z1 * d) with hz2
    have hz2n : ‖z2‖ < r2 := by
      rw [hz2, norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hne)]
      linarith
    apply h z1 z2 hz1 hz2n
    rw [hz2]
    field_simp
    ring
  by_contra hlt
  push Not at hlt
  have hd : 0 < ‖d‖ := by
    by_contra hd0
    push Not at hd0
    have : ‖d‖ = 0 := le_antisymm hd0 (norm_nonneg _)
    rw [this, mul_zero] at hlt
    exact absurd hlt (not_lt.mpr (norm_nonneg _))
  -- choose `t < 1` with `|a| < t r₁ r₂ |d|`
  set q : ℝ := ‖a‖ / (r1 * r2 * ‖d‖) with hq
  have hR : 0 < r1 * r2 * ‖d‖ := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hR]; exact hlt
  set t : ℝ := (1 + q) / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht]; linarith
  have hqt : ‖a‖ < t * (r1 * r2 * ‖d‖) := by
    have : ‖a‖ = q * (r1 * r2 * ‖d‖) := by rw [hq]; field_simp
    rw [this]
    exact mul_lt_mul_of_pos_right (by rw [ht]; linarith) hR
  -- evaluate at `z₂ = ± t r₂` and `z₁ = ± t r₁`, and use the parallelogram law
  obtain ⟨T2, hT2⟩ : ∃ T2 : ℂ, T2 = ((t * r2 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℂ, T1 = ((t * r1 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hs2 : ‖T2‖ = t * r2 := by
    rw [hT2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hs1 : ‖T1‖ = t * r1 := by
    rw [hT1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt2 : t * r2 < r2 := by nlinarith
  have hlt1 : t * r1 < r1 := by nlinarith
  have e1 : r1 * ‖b + T2 * d‖ ≤ ‖a + T2 * c‖ := h1 T2 (by rw [hs2]; exact hlt2)
  have e2 : r1 * ‖b - T2 * d‖ ≤ ‖a - T2 * c‖ := by
    have := h1 (-T2) (by rw [norm_neg, hs2]; exact hlt2)
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have e3 : r2 * ‖c + T1 * d‖ ≤ ‖a + T1 * b‖ := h2 T1 (by rw [hs1]; exact hlt1)
  have e4 : r2 * ‖c - T1 * d‖ ≤ ‖a - T1 * b‖ := by
    have := h2 (-T1) (by rw [norm_neg, hs1]; exact hlt1)
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have p1 := parallelogram_law_with_norm ℂ b (T2 * d)
  have p2 := parallelogram_law_with_norm ℂ a (T2 * c)
  have p3 := parallelogram_law_with_norm ℂ c (T1 * d)
  have p4 := parallelogram_law_with_norm ℂ a (T1 * b)
  rw [norm_mul, hs2] at p1 p2
  rw [norm_mul, hs1] at p3 p4
  have q1 : (r1 * ‖b + T2 * d‖) ^ 2 ≤ ‖a + T2 * c‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e1 2
  have q2 : (r1 * ‖b - T2 * d‖) ^ 2 ≤ ‖a - T2 * c‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e2 2
  have q3 : (r2 * ‖c + T1 * d‖) ^ 2 ≤ ‖a + T1 * b‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e3 2
  have q4 : (r2 * ‖c - T1 * d‖) ^ 2 ≤ ‖a - T1 * b‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e4 2
  have s1 : r1 ^ 2 * (2 * (‖b‖ ^ 2 + (t * r2 * ‖d‖) ^ 2)) ≤ 2 * (‖a‖ ^ 2 + (t * r2 * ‖c‖) ^ 2) := by
    rw [← p1, ← p2]
    calc r1 ^ 2 * (‖b + T2 * d‖ ^ 2 + ‖b - T2 * d‖ ^ 2)
        = (r1 * ‖b + T2 * d‖) ^ 2 + (r1 * ‖b - T2 * d‖) ^ 2 := by ring
      _ ≤ ‖a + T2 * c‖ ^ 2 + ‖a - T2 * c‖ ^ 2 := add_le_add q1 q2
  have s2 : r2 ^ 2 * (2 * (‖c‖ ^ 2 + (t * r1 * ‖d‖) ^ 2)) ≤ 2 * (‖a‖ ^ 2 + (t * r1 * ‖b‖) ^ 2) := by
    rw [← p3, ← p4]
    calc r2 ^ 2 * (‖c + T1 * d‖ ^ 2 + ‖c - T1 * d‖ ^ 2)
        = (r2 * ‖c + T1 * d‖) ^ 2 + (r2 * ‖c - T1 * d‖) ^ 2 := by ring
      _ ≤ ‖a + T1 * b‖ ^ 2 + ‖a - T1 * b‖ ^ 2 := add_le_add q3 q4
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hint : 0 ≤ (1 - t ^ 2) * (r1 ^ 2 * ‖b‖ ^ 2 + r2 ^ 2 * ‖c‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr ht2) (by positivity)
  have key : (t * (r1 * r2 * ‖d‖)) ^ 2 ≤ ‖a‖ ^ 2 := by linarith [s1, s2, hint]
  have key' : t * (r1 * r2 * ‖d‖) ≤ ‖a‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp key
  linarith

lemma genPoly_add {k : ℕ} (φ₁ φ₂ : Tensor k) (z : Fin k → ℂ) :
    genPoly (fun x => φ₁ x + φ₂ x) z = genPoly φ₁ z + genPoly φ₂ z := by
  unfold genPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

noncomputable def shrink {n : ℕ} (s : ℂ) (ψ : Tensor n) : Tensor n :=
  fun x => ψ x * ∏ a, if x a = 1 then s else 1

lemma genPoly_shrink {n : ℕ} (s : ℂ) (ψ : Tensor n) (z : Fin n → ℂ) :
    genPoly (shrink s ψ) z = genPoly ψ (fun a => s * z a) := by
  unfold genPoly shrink
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun a _ => ?_)
  split_ifs <;> ring

lemma continuous_prod_ite {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    Continuous (fun σ : ℂ => ∏ b, if P b then σ else 1) := by
  apply continuous_finsetProd
  intro b _
  by_cases hb : P b
  · simp only [hb, if_true]
    exact continuous_id
  · simp only [hb, if_false]
    exact continuous_const

def appEquiv (n : ℕ) : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin (n + n) → Fin 2) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd n i))
  left_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Fin.append_left a b i
    · exact Fin.append_right a b i
  right_inv v := by
    funext c
    refine Fin.addCases (fun i => ?_) (fun i => ?_) c
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i

lemma genPoly_opTensor {n : ℕ} (P : QubitMatrix n) (w : Fin (n + n) → ℂ) :
    genPoly (opTensor P) w =
      ∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2, P a b *
        ((∏ i : Fin n, if a i = 1 then w (Fin.castAdd n i) else 1) *
          ∏ i : Fin n, if b i = 1 then w (Fin.natAdd n i) else 1) := by
  unfold genPoly
  rw [← (appEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Fin.prod_univ_add]
  simp only [appEquiv, Equiv.coe_fn_mk, opTensor, Fin.append_left, Fin.append_right]

lemma genPoly_zero {m : ℕ} (ψ : Tensor m) : genPoly ψ (fun _ => 0) = ψ (fun _ => 0) := by
  unfold genPoly
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · rw [Finset.prod_eq_one]
    · ring
    · intro a _
      simp
  · intro v _ hv
    have : ∃ a, v a ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨a, ha⟩ := this
    have ha1 : v a = 1 := by
      revert ha
      generalize v a = u
      fin_cases u <;> simp
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha1]), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The generating function of a "pair tensor" `θ x y` in two groups of variables. -/
noncomputable def G2 {N : ℕ} (θ : (Fin N → Fin 2) → Tensor N) (z w : Fin N → ℂ) : ℂ :=
  genPoly (fun x => genPoly (θ x) w) z

lemma G2_cons {k : ℕ} (θ : (Fin (k + 1) → Fin 2) → Tensor (k + 1)) (z1 w1 : ℂ)
    (z w : Fin k → ℂ) :
    G2 θ (Fin.cons z1 z) (Fin.cons w1 w) =
      G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w
      + z1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 0 y)) z w
      + w1 * G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 1 y)) z w
      + z1 * w1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w := by
  unfold G2
  rw [genPoly_cons]
  simp only [Fin.tail_cons, Fin.cons_zero]
  have h : ∀ b : Fin 2, slice (fun x => genPoly (θ x) (Fin.cons w1 w)) b =
      fun x => genPoly (fun y => θ (Fin.cons b x) (Fin.cons 0 y)) w
        + w1 * genPoly (fun y => θ (Fin.cons b x) (Fin.cons 1 y)) w := by
    intro b
    funext x
    simp only [slice]
    rw [genPoly_cons]
    simp only [Fin.tail_cons, Fin.cons_zero]
    rfl
  rw [h 0, h 1, genPoly_add, genPoly_add, genPoly_const_mul, genPoly_const_mul]
  ring

lemma genPoly_fin0 (φ : Tensor 0) (z : Fin 0 → ℂ) : genPoly φ z = φ (fun a => a.elim0) := by
  unfold genPoly
  rw [Finset.sum_eq_single (fun a => a.elim0) (fun y _ hy => absurd (Subsingleton.elim y _) hy)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]

/-- Full contraction of a pair tensor: if its generating function has no zero on
`D_r^N × D_{r'}^N` with `r r' > 1`, then the diagonal sum `∑_x θ x x` is nonzero. -/
theorem full_contract : ∀ (N : ℕ) (θ : (Fin N → Fin 2) → Tensor N) (r r' : ℝ), 0 < r → 0 < r' →
    1 < r * r' →
    (∀ z w : Fin N → ℂ, (∀ a, ‖z a‖ < r) → (∀ a, ‖w a‖ < r') → G2 θ z w ≠ 0) →
    ∑ x, θ x x ≠ 0
  | 0, θ, r, r', _, _, _, h => by
      have h0 := h (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
      unfold G2 at h0
      rw [genPoly_fin0, genPoly_fin0] at h0
      rw [Finset.sum_eq_single (fun a => a.elim0) (fun y _ hy => absurd (Subsingleton.elim y _) hy)
        (fun h => absurd (Finset.mem_univ _) h)]
      exact h0
  | k + 1, θ, r, r', hr, hr', hrr, h => by
      have hsum : ∑ x, θ x x = ∑ x : Fin k → Fin 2,
          (θ (Fin.cons 0 x) (Fin.cons 0 x) + θ (Fin.cons 1 x) (Fin.cons 1 x)) := by
        rw [← (consEquiv2 k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
          ← Finset.sum_add_distrib]
        rfl
      rw [hsum]
      apply full_contract k (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y) +
        θ (Fin.cons 1 x) (Fin.cons 1 y)) r r' hr hr' hrr
      intro z w hz hw
      have hG' : G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y) +
          θ (Fin.cons 1 x) (Fin.cons 1 y)) z w =
          G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w +
            G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w := by
        unfold G2
        rw [← genPoly_add]
        congr 1
        funext x
        rw [genPoly_add]
      have hF : ∀ z1 w1 : ℂ, ‖z1‖ < r → ‖w1‖ < r' →
          G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w
          + z1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 0 y)) z w
          + w1 * G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 1 y)) z w
          + z1 * w1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w ≠ 0 := by
        intro z1 w1 hz1 hw1
        rw [← G2_cons]
        apply h
        · intro a
          refine Fin.cases ?_ (fun i => ?_) a
          · simpa using hz1
          · simpa using hz i
        · intro a
          refine Fin.cases ?_ (fun i => ?_) a
          · simpa using hw1
          · simpa using hw i
      have hA := hF 0 0 (by rw [norm_zero]; exact hr) (by rw [norm_zero]; exact hr')
      simp only [zero_mul, add_zero] at hA
      have hineq := asano hr hr' hF
      rw [hG']
      intro hzero
      have hda : G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w =
          -G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w := by
        linear_combination hzero
      rw [hda, norm_neg] at hineq
      have hpos := norm_pos_iff.mpr hA
      nlinarith

/-- Swapping the two halves of a `2n`-bit string. -/
def swapH {n : ℕ} {α : Type*} (Y : Fin (n + n) → α) : Fin (n + n) → α :=
  Fin.append (fun i => Y (Fin.natAdd n i)) (fun i => Y (Fin.castAdd n i))

lemma genPoly_opTensor_swap {n : ℕ} (B : QubitMatrix n) (w : Fin (n + n) → ℂ) :
    genPoly (fun Y => opTensor B (swapH Y)) w = genPoly (opTensor B) (swapH w) := by
  rw [genPoly_opTensor]
  unfold genPoly
  rw [← (appEquiv n).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
  simp only [appEquiv, Equiv.coe_fn_mk, opTensor, swapH, Fin.append_left, Fin.append_right]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

/-- The trace of a product of two Lee–Yang operators with radii `r r' > 1` is nonzero. -/
theorem trace_ne_zero {n : ℕ} (A B : QubitMatrix n) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
    (hrr : 1 < r * r') (hA : IsLYn (fun _ => r) (opTensor A))
    (hB : IsLYn (fun _ => r') (opTensor B)) : (A * B).trace ≠ 0 := by
  have htr : (A * B).trace = ∑ X, opTensor A X * opTensor B (swapH X) := by
    rw [← (appEquiv n).sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    simp only [appEquiv, Equiv.coe_fn_mk, opTensor, swapH, Fin.append_left, Fin.append_right]
  rw [htr]
  apply full_contract (n + n) (fun X Y => opTensor A X * opTensor B (swapH Y)) r r' hr hr' hrr
  intro z w hz hw
  unfold G2
  have h1 : (fun X => genPoly (fun Y => opTensor A X * opTensor B (swapH Y)) w) =
      fun X => opTensor A X * genPoly (opTensor B) (swapH w) := by
    funext X
    rw [genPoly_const_mul (opTensor A X) (fun Y => opTensor B (swapH Y)) w,
      genPoly_opTensor_swap]
  rw [h1]
  have h2 : genPoly (fun X => opTensor A X * genPoly (opTensor B) (swapH w)) z =
      genPoly (opTensor A) z * genPoly (opTensor B) (swapH w) := by
    unfold genPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [h2]
  apply mul_ne_zero (hA.2 z hz)
  apply hB.2
  intro a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · show ‖Fin.append (fun i => w (Fin.natAdd n i)) (fun i => w (Fin.castAdd n i))
      (Fin.castAdd n i)‖ < r'
    rw [Fin.append_left]
    exact hw _
  · show ‖Fin.append (fun i => w (Fin.natAdd n i)) (fun i => w (Fin.castAdd n i))
      (Fin.natAdd n i)‖ < r'
    rw [Fin.append_right]
    exact hw _

end LY4

open LY4 in
theorem solution {n : ℕ} (P : QubitMatrix n) (hP : P.IsHermitian) (hPLY : IsLY 1 (opTensor P))
    (hP00 : 0 < (P 0 0).re) (ρ : QubitMatrix n) (hρ : IsDensity ρ)
    (hρLY : IsLY 1 (opTensor ρ)) :
    0 ≤ (Matrix.trace (ρ * P)).re := by
  -- the deformed states `ρ_s = D_s^{⊗n} ρ D_s^{⊗n}`
  let c : ℝ → (Fin n → Fin 2) → ℂ := fun s x => ∏ a, if x a = 1 then (s : ℂ) else 1
  let ρs : ℝ → QubitMatrix n := fun s => Matrix.of fun x y => c s x * ρ x y * c s y
  have hc_conj : ∀ s x, star (c s x) = c s x := by
    intro s x
    simp only [c, star_prod]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    split_ifs <;> simp
  have hρs_herm : ∀ s, (ρs s).IsHermitian := by
    intro s
    ext x y
    simp only [ρs, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', hc_conj]
    rw [show star (ρ y x) = ρ x y from by
      have := hρ.1.1
      exact congrFun (congrFun this x) y]
    ring
  have htr_real : ∀ s, ((ρs s * P).trace).im = 0 := by
    intro s
    rw [← Complex.conj_eq_iff_im]
    have h := Matrix.trace_conjTranspose (ρs s * P)
    rw [Matrix.conjTranspose_mul, hP.eq, (hρs_herm s).eq, Matrix.trace_mul_comm] at h
    exact h.symm
  -- the tensor of `ρ_s` is the shrunk tensor of `ρ`
  have hopT : ∀ s, opTensor (ρs s) = shrink (s : ℂ) (opTensor ρ) := by
    intro s
    funext X
    simp only [opTensor, ρs, c, shrink, Matrix.of_apply]
    rw [Fin.prod_univ_add]
    ring
  have hLYs : ∀ s : ℝ, 0 < s → IsLYn (fun _ => 1 / s) (opTensor (ρs s)) := by
    intro s hs
    refine ⟨fun _ => by positivity, ?_⟩
    intro z hz
    rw [hopT, genPoly_shrink]
    apply hρLY.2.2
    intro a
    have := hz a
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [lt_div_iff₀ hs] at this
    linarith
  have hne : ∀ s : ℝ, 0 < s → s < 1 → (ρs s * P).trace ≠ 0 := by
    intro s hs hs1
    apply trace_ne_zero (ρs s) P (1 / s) 1 (by positivity) one_pos _ (hLYs s hs) hPLY.2
    rw [mul_one, lt_div_iff₀ hs, one_mul]
    exact hs1
  -- at `s = 0` only the entry `⟨0|ρ|0⟩⟨0|P|0⟩` survives
  have hρ00 : 0 < (ρ 0 0).re := by
    have h1 : 0 ≤ ρ 0 0 := hρ.1.diag_nonneg
    have h2 : ρ 0 0 ≠ 0 := by
      have := hρLY.2.2 (fun _ => 0) (fun _ => by simp)
      rw [genPoly_zero] at this
      exact this
    have h3 := Complex.nonneg_iff.mp h1
    rcases lt_or_eq_of_le h3.1 with hlt | heq
    · exact hlt
    · exfalso
      apply h2
      apply Complex.ext
      · simp [← heq]
      · simp [h3.2]
  have hc0 : ∀ x : Fin n → Fin 2, c 0 x = if x = 0 then 1 else 0 := by
    intro x
    simp only [c]
    split_ifs with hx
    · subst hx
      apply Finset.prod_eq_one
      intro a _
      simp
    · have : ∃ a, x a = 1 := by
        by_contra hcon
        push Not at hcon
        apply hx
        funext a
        have := hcon a
        revert this
        generalize x a = u
        fin_cases u <;> simp
      obtain ⟨a, ha⟩ := this
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp [ha]
  have htr0 : (ρs 0 * P).trace = ρ 0 0 * P 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ρs, Matrix.of_apply, hc0]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro y _ hy
        simp [hy]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hg0 : 0 < ((ρs 0 * P).trace).re := by
    rw [htr0]
    have hρim : (ρ 0 0).im = 0 := by
      have := Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := 0))
      exact this.2.symm
    have hPim : (P 0 0).im = 0 := by
      have h := congrFun (congrFun hP.eq 0) 0
      rw [Matrix.conjTranspose_apply] at h
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [Complex.mul_re, hρim, hPim]
    simp only [mul_zero, sub_zero]
    exact mul_pos hρ00 hP00
  -- continuity of `s ↦ Tr(ρ_s P)`
  have hcont : Continuous (fun s : ℝ => ((ρs s * P).trace).re) := by
    apply Complex.continuous_re.comp
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ρs, Matrix.of_apply, c]
    apply continuous_finsetSum
    intro x _
    apply continuous_finsetSum
    intro y _
    apply Continuous.mul _ continuous_const
    apply Continuous.mul _ ((continuous_prod_ite _).comp Complex.continuous_ofReal)
    exact ((continuous_prod_ite _).comp Complex.continuous_ofReal).mul continuous_const
  have hρs1 : ρs 1 = ρ := by
    ext x y
    simp [ρs, c]
  -- intermediate value argument
  by_contra hneg
  push Not at hneg
  have hneg' : ((ρs 1 * P).trace).re < 0 := by rw [hρs1]; exact hneg
  have hsub := intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn
  obtain ⟨s, hs, hs0⟩ := hsub ⟨hneg'.le, hg0.le⟩
  have hs_pos : 0 < s := by
    rcases lt_or_eq_of_le hs.1 with h | h
    · exact h
    · subst h
      linarith
  have hs_lt : s < 1 := by
    rcases lt_or_eq_of_le hs.2 with h | h
    · exact h
    · subst h
      linarith
  apply hne s hs_pos hs_lt
  apply Complex.ext
  · exact hs0
  · exact htr_real s
