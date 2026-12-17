-- Prove2me | solution 1 for LeeYangTensors.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:45:00.688661+00:00
-- url     : https://prove2.me/submissions/c6b8fac6-85bc-4e0d-a12d-5d9981856cd1

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Theorems.hex_b7.hex_17.Thm_LeeYangTensors_corollary_1

open ComplexConjugate
open Filter Topology
open Matrix

open LeeYangTensors

namespace LY6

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

/-- The Hermitian inner product `⟨u|v⟩ = ∑ conj(u_x) v_x`. -/
def ip {n : ℕ} (u v : Tensor n) : ℂ := ∑ x, conj (u x) * v x

/-- The squared Euclidean norm. -/
noncomputable def nsq {n : ℕ} (v : Tensor n) : ℝ := ∑ x, ‖v x‖ ^ 2

lemma ip_conj {n : ℕ} (u v : Tensor n) : conj (ip u v) = ip v u := by
  unfold ip
  rw [map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_mul, Complex.conj_conj, mul_comm]

lemma ip_self {n : ℕ} (v : Tensor n) : ip v v = (nsq v : ℂ) := by
  unfold ip nsq
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma ip_add_right {n : ℕ} (u v w : Tensor n) : ip u (v + w) = ip u v + ip u w := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Pi.add_apply]
  ring

lemma ip_smul_right {n : ℕ} (u v : Tensor n) (c : ℂ) : ip u (c • v) = c * ip u v := by
  unfold ip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma ip_add_left {n : ℕ} (u v w : Tensor n) : ip (u + v) w = ip u w + ip v w := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Pi.add_apply, map_add]
  ring

lemma ip_smul_left {n : ℕ} (u v : Tensor n) (c : ℂ) : ip (c • u) v = conj c * ip u v := by
  unfold ip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

lemma nsq_nonneg {n : ℕ} (v : Tensor n) : 0 ≤ nsq v :=
  Finset.sum_nonneg (fun _ _ => by positivity)

lemma nsq_pos {n : ℕ} (v : Tensor n) (hv : v ≠ 0) : 0 < nsq v := by
  rcases lt_or_eq_of_le (nsq_nonneg v) with h | h
  · exact h
  · exfalso
    apply hv
    funext x
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by positivity)).mp h.symm x
      (Finset.mem_univ x)
    simpa using this

lemma nsq_smul {n : ℕ} (c : ℂ) (v : Tensor n) : nsq (c • v) = ‖c‖ ^ 2 * nsq v := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  ring

lemma norm_ip_le {n : ℕ} (u v : Tensor n) :
    ‖ip u v‖ ≤ Real.sqrt (nsq u) * Real.sqrt (nsq v) := by
  calc ‖ip u v‖ ≤ ∑ x, ‖u x‖ * ‖v x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [norm_mul, Complex.norm_conj]
    _ ≤ Real.sqrt (nsq u) * Real.sqrt (nsq v) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma genPoly_conj {n : ℕ} (u : Tensor n) (z : Fin n → ℂ) :
    genPoly (fun x => conj (u x)) z = conj (genPoly u (fun a => conj (z a))) := by
  unfold genPoly
  rw [map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl (fun a _ => ?_)
  split_ifs <;> simp

lemma genPoly_smul {n : ℕ} (c : ℂ) (v : Tensor n) (z : Fin n → ℂ) :
    genPoly (c • v) z = c * genPoly v z := by
  rw [← genPoly_const_mul]
  rfl

lemma isLY_smul {n : ℕ} (r : ℝ) (c : ℂ) (hc : c ≠ 0) (v : Tensor n) (hv : IsLY r v) :
    IsLY r (c • v) := by
  refine ⟨hv.1, hv.2.1, ?_⟩
  intro z hz
  rw [genPoly_smul]
  exact mul_ne_zero hc (hv.2.2 z hz)

/-- Two Lee–Yang vectors of radius `r > 1` are never orthogonal. -/
lemma ip_ne_zero {n : ℕ} (r : ℝ) (hr : 1 < r) (u v : Tensor n) (hu : IsLY r u)
    (hv : IsLY r v) : ip u v ≠ 0 := by
  have hr0 : 0 < r := by linarith
  have h := full_contract n (fun x y => conj (u x) * v y) r r hr0 hr0 (by nlinarith) ?_
  · exact h
  intro z w hz hw
  unfold G2
  have h1 : (fun x => genPoly (fun y => conj (u x) * v y) w) =
      fun x => conj (u x) * genPoly v w := by
    funext x
    exact genPoly_const_mul _ _ _
  rw [h1]
  have h2 : genPoly (fun x => conj (u x) * genPoly v w) z =
      genPoly (fun x => conj (u x)) z * genPoly v w := by
    unfold genPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [h2, genPoly_conj]
  apply mul_ne_zero
  · intro h0
    apply hu.2.2 (fun a => conj (z a)) (fun a => by rw [Complex.norm_conj]; exact hz a)
    have := congrArg conj h0
    rwa [Complex.conj_conj, map_zero] at this
  · exact hv.2.2 w hw

/-- The conjugate product vector `e(z̄)_y = ∏_{a : y_a = 1} conj(z_a)`. -/
def econj {n : ℕ} (z : Fin n → ℂ) : Tensor n := fun y => ∏ a, if y a = 1 then conj (z a) else 1

lemma ip_econj {n : ℕ} (v : Tensor n) (z : Fin n → ℂ) : ip v (econj z) = conj (genPoly v z) := by
  unfold ip econj genPoly
  rw [map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl (fun a _ => ?_)
  split_ifs <;> simp

lemma genPoly_mulVec_econj {n : ℕ} (P : QubitMatrix n) (z u : Fin n → ℂ) :
    genPoly (P *ᵥ econj z) u = genPoly (opTensor P) (Fin.append u (fun a => conj (z a))) := by
  rw [genPoly_opTensor]
  simp only [Fin.append_left, Fin.append_right]
  unfold genPoly econj
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

end LY6

open LY6 in
theorem solution {n : ℕ} (r : ℝ) (hr : 1 < r) (P : QubitMatrix n) (hPh : P.IsHermitian)
    (hPP : P * P = P) (hLY : IsLY r (opTensor P)) :
    P.rank < 2 := by
  have hr0 : 0 < r := by linarith
  -- the case `n = 0` is trivial
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have := Matrix.rank_le_card_width P
    simp at this
    omega
  by_contra hrank
  push Not at hrank
  set V : Submodule ℂ (Tensor n) := LinearMap.range P.mulVecLin with hV
  have hfr : 2 ≤ Module.finrank ℂ V := hrank
  -- vectors of the range are fixed by `P`, and `P` is self-adjoint
  have hfix : ∀ v ∈ V, P *ᵥ v = v := by
    intro v hv
    obtain ⟨u, rfl⟩ := hv
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPP]
  have hadj : ∀ v ∈ V, ∀ w, ip v (P *ᵥ w) = ip v w := by
    intro v hv w
    have h1 : ip v (P *ᵥ w) = ip (P *ᵥ v) w := by
      unfold ip
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
      have hxy : conj (P y x) = P x y := by
        have := congrFun (congrFun hPh x) y
        rw [Matrix.conjTranspose_apply] at this
        exact this
      rw [map_mul, hxy]
      ring
    rw [h1, hfix v hv]
  -- the Lee–Yang vectors `P e(z̄)` in the range
  have hw_LY : ∀ z : Fin n → ℂ, (∀ a, ‖z a‖ < r) → IsLY r (P *ᵥ econj z) := by
    intro z hz
    refine ⟨hr0, fun _ => hr0, ?_⟩
    intro u hu
    rw [genPoly_mulVec_econj]
    apply hLY.2.2
    intro a
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · show ‖Fin.append u (fun a => conj (z a)) (Fin.castAdd n i)‖ < r
      rw [Fin.append_left]
      exact hu i
    · show ‖Fin.append u (fun a => conj (z a)) (Fin.natAdd n i)‖ < r
      rw [Fin.append_right, Complex.norm_conj]
      exact hz i
  have hw_V : ∀ u, P *ᵥ u ∈ V := fun u => ⟨u, Matrix.mulVecLin_apply P u⟩
  have hne_of_LY : ∀ v : Tensor n, IsLY r v → v ≠ 0 := by
    intro v hv h0
    have := hv.2.2 (fun _ => 0) (fun _ => by simp; exact hr0)
    rw [h0] at this
    apply this
    simp [genPoly]
  -- normalization
  have hnorm : ∀ v : Tensor n, v ≠ 0 →
      nsq (((Real.sqrt (nsq v))⁻¹ : ℝ) • v : Tensor n) = 1 := by
    intro v hv
    have hpos := nsq_pos v hv
    rw [show (((Real.sqrt (nsq v))⁻¹ : ℝ) • v : Tensor n) =
      (((Real.sqrt (nsq v))⁻¹ : ℝ) : ℂ) • v from rfl]
    rw [nsq_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos (Real.sqrt_pos.mpr hpos), inv_pow, Real.sq_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  -- the set `T` of unit Lee–Yang vectors in the range
  set T : Set (Tensor n) := {v | v ∈ V ∧ nsq v = 1 ∧ IsLY r v} with hT
  have hnsq_cont : Continuous (fun v : Tensor n => nsq v) := by
    unfold nsq
    exact continuous_finsetSum _ (fun x _ => ((continuous_apply x).norm).pow 2)
  have hT_closed : IsClosed T := by
    apply IsSeqClosed.isClosed
    intro vs v hvs hlim
    have hVc : IsClosed (V : Set (Tensor n)) := Submodule.closed_of_finiteDimensional V
    have hvV : v ∈ V := hVc.mem_of_tendsto hlim (Eventually.of_forall (fun j => (hvs j).1))
    have hvn : nsq v = 1 := by
      have h1 : Tendsto (fun j => nsq (vs j)) atTop (𝓝 (nsq v)) :=
        (hnsq_cont.tendsto v).comp hlim
      have h2 : (fun j => nsq (vs j)) = fun _ => (1 : ℝ) := funext (fun j => (hvs j).2.1)
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hvne : v ≠ 0 := by
      intro h0
      rw [h0] at hvn
      simp [nsq] at hvn
    refine ⟨hvV, hvn, hr0, ?_⟩
    exact LeeYangTensors.corollary_1 hnpos (fun _ => r) vs v (tendsto_pi_nhds.mp hlim)
      (fun j _ => (hvs j).2.2.2) hvne
  have hT_bdd : T ⊆ Metric.closedBall 0 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun x => ?_)
    have h1 : ‖v x‖ ^ 2 ≤ nsq v :=
      Finset.single_le_sum (f := fun y => ‖v y‖ ^ 2) (fun y _ => by positivity)
        (Finset.mem_univ x)
    rw [hv.2.1] at h1
    nlinarith [norm_nonneg (v x)]
  have hT_compact : IsCompact T :=
    Metric.isCompact_of_isClosed_isBounded hT_closed (Metric.isBounded_closedBall.subset hT_bdd)
  -- Property 3: a unit vector of the range outside `LY(r)` is orthogonal to a vector of `T`
  have hprop3 : ∀ v ∈ V, ¬ IsLY r v → ∃ w ∈ T, ip v w = 0 := by
    intro v hv hnot
    have : ∃ z : Fin n → ℂ, (∀ a, ‖z a‖ < r) ∧ genPoly v z = 0 := by
      by_contra hcon
      push Not at hcon
      exact hnot ⟨hr0, fun _ => hr0, fun z hz => hcon z hz⟩
    obtain ⟨z, hz, hz0⟩ := this
    have hLYw := hw_LY z hz
    have hw0 := hne_of_LY _ hLYw
    refine ⟨(((Real.sqrt (nsq (P *ᵥ econj z)))⁻¹ : ℝ) : ℂ) • (P *ᵥ econj z), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact V.smul_mem _ (hw_V _)
    · exact hnorm _ hw0
    · apply isLY_smul r _ _ _ hLYw
      have := Real.sqrt_pos.mpr (nsq_pos _ hw0)
      exact_mod_cast (inv_pos.mpr this).ne'
    · rw [ip_smul_right, hadj v hv, ip_econj, hz0, map_zero, mul_zero]
  -- a first vector `x0 ∈ T`
  have hVne : ∃ v : V, v ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := V)).mp (by omega)
  obtain ⟨⟨v1, hv1V⟩, hv1⟩ := hVne
  have hv1ne : v1 ≠ 0 := fun h => hv1 (by simp [h])
  obtain ⟨x0, hx0T⟩ : ∃ x0, x0 ∈ T := by
    by_cases hLY1 : IsLY r v1
    · refine ⟨(((Real.sqrt (nsq v1))⁻¹ : ℝ) : ℂ) • v1, V.smul_mem _ hv1V, hnorm v1 hv1ne, ?_⟩
      apply isLY_smul r _ _ _ hLY1
      have := Real.sqrt_pos.mpr (nsq_pos _ hv1ne)
      exact_mod_cast (inv_pos.mpr this).ne'
    · obtain ⟨w, hwT, -⟩ := hprop3 v1 hv1V hLY1
      exact ⟨w, hwT⟩
  obtain ⟨hx0V, hx0n, hx0LY⟩ := hx0T
  -- a unit vector `y0` of the range orthogonal to `x0`
  let ipL : Tensor n →ₗ[ℂ] ℂ :=
    { toFun := fun v => ip x0 v
      map_add' := fun v w => ip_add_right x0 v w
      map_smul' := fun c v => by simp only [RingHom.id_apply, smul_eq_mul]; exact ip_smul_right x0 v c }
  let φ : V →ₗ[ℂ] ℂ := ipL.comp V.subtype
  have hker : 1 ≤ Module.finrank ℂ (LinearMap.ker φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      rwa [Module.finrank_self] at this
    omega
  obtain ⟨⟨⟨y, hyV⟩, hyker⟩, hyne⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := LinearMap.ker φ)).mp (by omega)
  have hy0 : y ≠ 0 := fun h => hyne (by simp [h])
  have hxy : ip x0 y = 0 := by
    have := LinearMap.mem_ker.mp hyker
    exact this
  obtain ⟨y0, hy0def⟩ : ∃ y0 : Tensor n, y0 = (((Real.sqrt (nsq y))⁻¹ : ℝ) : ℂ) • y :=
    ⟨_, rfl⟩
  have hy0V : y0 ∈ V := by rw [hy0def]; exact V.smul_mem _ hyV
  have hy0n : nsq y0 = 1 := by rw [hy0def]; exact hnorm y hy0
  have hxy0 : ip x0 y0 = 0 := by rw [hy0def, ip_smul_right, hxy, mul_zero]
  have hyx0 : ip y0 x0 = 0 := by rw [← ip_conj, hxy0, map_zero]
  -- the great circle from `x0` to `y0`
  let pth : ℝ → Tensor n := fun θ => ((Real.cos θ : ℝ) : ℂ) • x0 + ((Real.sin θ : ℝ) : ℂ) • y0
  have hcomb : ∀ a b : ℝ, nsq (((a : ℂ)) • x0 + ((b : ℂ)) • y0) = a ^ 2 + b ^ 2 := by
    intro a b
    apply Complex.ofReal_injective
    rw [← ip_self, ip_add_left, ip_add_right, ip_add_right]
    simp only [ip_smul_left, ip_smul_right]
    rw [ip_self x0, ip_self y0, hx0n, hy0n, hxy0, hyx0]
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  have hpth_V : ∀ θ, pth θ ∈ V := fun θ => V.add_mem (V.smul_mem _ hx0V) (V.smul_mem _ hy0V)
  have hpth_n : ∀ θ, nsq (pth θ) = 1 := by
    intro θ
    rw [hcomb, Real.cos_sq_add_sin_sq]
  have hpth_cont : Continuous pth := by
    apply Continuous.add
    · exact (Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const
    · exact (Complex.continuous_ofReal.comp Real.continuous_sin).smul continuous_const
  have hpth0 : pth 0 = x0 := by
    simp [pth]
  have hpthπ : pth (Real.pi / 2) = y0 := by
    simp [pth]
  -- the closed set of parameters with `pth θ ∈ T`
  set A : Set ℝ := Set.Icc 0 (Real.pi / 2) ∩ pth ⁻¹' T with hA
  have hA_closed : IsClosed A := isClosed_Icc.inter (hT_closed.preimage hpth_cont)
  have hpi : 0 < Real.pi / 2 := by positivity
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hpi.le⟩, by rw [Set.mem_preimage, hpth0]; exact ⟨hx0V, hx0n, hx0LY⟩⟩
  have hbdd : BddAbove A := ⟨Real.pi / 2, fun θ hθ => hθ.1.2⟩
  set θ0 := sSup A with hθ0
  have hθ0A : θ0 ∈ A := hA_closed.csSup_mem ⟨0, h0A⟩ hbdd
  have hπA : Real.pi / 2 ∉ A := by
    intro h
    have hy0LY : IsLY r y0 := by
      have := h.2
      rw [Set.mem_preimage, hpthπ] at this
      exact this.2.2
    exact ip_ne_zero r hr x0 y0 hx0LY hy0LY hxy0
  have hθ0lt : θ0 < Real.pi / 2 := by
    rcases lt_or_eq_of_le hθ0A.1.2 with h | h
    · exact h
    · exfalso
      rw [h] at hθ0A
      exact hπA hθ0A
  have hθ0T : pth θ0 ∈ T := hθ0A.2
  -- the minimum `m > 0` of `|⟨w|pth θ0⟩|` over `T`
  have hf_cont : Continuous (fun w : Tensor n => ‖ip w (pth θ0)‖) := by
    apply Continuous.norm
    unfold ip
    exact continuous_finsetSum _ (fun x _ =>
      (Complex.continuous_conj.comp (continuous_apply x)).mul continuous_const)
  obtain ⟨wmin, hwminT, hmin⟩ :=
    hT_compact.exists_isMinOn ⟨pth θ0, hθ0T⟩ hf_cont.continuousOn
  set m := ‖ip wmin (pth θ0)‖ with hm
  have hmpos : 0 < m :=
    norm_pos_iff.mpr (ip_ne_zero r hr wmin (pth θ0) hwminT.2.2 hθ0T.2.2)
  -- a parameter slightly beyond `θ0`
  set β := min (θ0 + m / 4) (Real.pi / 2) with hβ
  have hβgt : θ0 < β := lt_min (by linarith) hθ0lt
  have hβle : β ≤ Real.pi / 2 := min_le_right _ _
  have hβnotA : β ∉ A := fun h => absurd (le_csSup hbdd h) (not_le.mpr hβgt)
  have hβnotLY : ¬ IsLY r (pth β) := by
    intro h
    apply hβnotA
    exact ⟨⟨le_trans hθ0A.1.1 hβgt.le, hβle⟩, hpth_V β, hpth_n β, h⟩
  obtain ⟨w, hwT, hw0⟩ := hprop3 (pth β) (hpth_V β) hβnotLY
  have hw0' : ip w (pth β) = 0 := by rw [← ip_conj, hw0, map_zero]
  have hmle : m ≤ ‖ip w (pth θ0)‖ := isMinOn_iff.mp hmin w hwT
  -- but `pth θ0` is close to `pth β`
  have hdiff : pth θ0 = (((Real.cos θ0 - Real.cos β : ℝ) : ℂ) • x0 +
      ((Real.sin θ0 - Real.sin β : ℝ) : ℂ) • y0) + pth β := by
    funext x
    simp only [pth, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hip : ip w (pth θ0) = ip w (((Real.cos θ0 - Real.cos β : ℝ) : ℂ) • x0 +
      ((Real.sin θ0 - Real.sin β : ℝ) : ℂ) • y0) := by
    rw [hdiff, ip_add_right, hw0', add_zero]
  have hcs := Real.abs_cos_sub_cos_le θ0 β
  have hsn := Real.abs_sin_sub_sin_le θ0 β
  have habs : |θ0 - β| ≤ m / 4 := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    have := min_le_left (θ0 + m / 4) (Real.pi / 2)
    linarith
  have hd : nsq (((Real.cos θ0 - Real.cos β : ℝ) : ℂ) • x0 +
      ((Real.sin θ0 - Real.sin β : ℝ) : ℂ) • y0) < m ^ 2 := by
    rw [hcomb]
    have h1 : (Real.cos θ0 - Real.cos β) ^ 2 ≤ (m / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcs.trans habs) 2
    have h2 : (Real.sin θ0 - Real.sin β) ^ 2 ≤ (m / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsn.trans habs) 2
    nlinarith
  have hcsw := norm_ip_le w (((Real.cos θ0 - Real.cos β : ℝ) : ℂ) • x0 +
      ((Real.sin θ0 - Real.sin β : ℝ) : ℂ) • y0)
  rw [hwT.2.1, Real.sqrt_one, one_mul, ← hip] at hcsw
  have hlt : Real.sqrt (nsq (((Real.cos θ0 - Real.cos β : ℝ) : ℂ) • x0 +
      ((Real.sin θ0 - Real.sin β : ℝ) : ℂ) • y0)) < m :=
    (Real.sqrt_lt' hmpos).mpr hd
  linarith
