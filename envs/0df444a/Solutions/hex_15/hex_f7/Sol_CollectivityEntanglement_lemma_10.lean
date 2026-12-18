-- Prove2me | solution 1 for CollectivityEntanglement.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:22:37.020494+00:00
-- url     : https://prove2.me/submissions/9a242785-bc03-4bbb-b4f2-fea66af0f1f1

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

open CollectivityEntanglement
open Classical

namespace A4CL10

variable {κ κ1 κ2 : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ1] [DecidableEq κ1]
  [Fintype κ2] [DecidableEq κ2]

lemma vnorm_sq (v : κ → ℂ) : vnorm v ^ 2 = ∑ x, Complex.normSq (v x) := by
  unfold vnorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _))]

lemma vnorm_nonneg (v : κ → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vnorm_eq_euclid (v : κ → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold vnorm
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.normSq_eq_norm_sq]

lemma inner_eq_euclid (v w : κ → ℂ) :
    inner v w = @Inner.inner ℂ _ _ (WithLp.toLp 2 v : EuclideanSpace ℂ κ) (WithLp.toLp 2 w) := by
  unfold CollectivityEntanglement.inner
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [mul_comm]

lemma norm_inner_le (v w : κ → ℂ) : ‖inner v w‖ ≤ vnorm v * vnorm w := by
  rw [inner_eq_euclid, vnorm_eq_euclid, vnorm_eq_euclid]
  exact norm_inner_le_norm _ _

lemma vnorm_mulVec_le (M : Matrix κ κ ℂ) (v : κ → ℂ) : vnorm (M *ᵥ v) ≤ opNorm M * vnorm v := by
  rw [vnorm_eq_euclid, vnorm_eq_euclid]
  unfold opNorm
  have h := (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 v)
  rwa [Matrix.toEuclideanCLM_toLp] at h

lemma opNorm_nonneg' (M : Matrix κ κ ℂ) : 0 ≤ opNorm M := norm_nonneg _

/-- Action of a Kronecker product on a sum of simple tensors. -/
lemma kron_mulVec {r : ℕ} (X : Matrix κ1 κ1 ℂ) (Y : Matrix κ2 κ2 ℂ) (c : Fin r → ℂ)
    (a : Fin r → κ1 → ℂ) (b : Fin r → κ2 → ℂ) :
    Matrix.kronecker X Y *ᵥ (fun x => ∑ k, c k * a k x.1 * b k x.2) =
      fun x => ∑ k, c k * (X *ᵥ a k) x.1 * (Y *ᵥ b k) x.2 := by
  funext ⟨x1, x2⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  have step : ∀ y1 y2 k, X x1 y1 * Y x2 y2 * (c k * a k y1 * b k y2) =
      c k * (X x1 y1 * a k y1) * (Y x2 y2 * b k y2) := by intros; ring
  simp only [step]
  exact (Finset.sum_congr rfl (fun y1 _ => Finset.sum_comm)).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl (fun k _ => Finset.sum_comm)))

/-- Inner product of two sums of simple tensors. -/
lemma inner_tensor {r s : ℕ} (c : Fin r → ℂ) (a : Fin r → κ1 → ℂ) (b : Fin r → κ2 → ℂ)
    (d : Fin s → ℂ) (u : Fin s → κ1 → ℂ) (v : Fin s → κ2 → ℂ) :
    inner (fun x : κ1 × κ2 => ∑ j, c j * a j x.1 * b j x.2)
      (fun x : κ1 × κ2 => ∑ k, d k * u k x.1 * v k x.2) =
      ∑ j, ∑ k, star (c j) * d k * inner (a j) (u k) * inner (b j) (v k) := by
  unfold CollectivityEntanglement.inner
  simp only [Fintype.sum_prod_type, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  have step : ∀ x1 x2 k j, star (b j x2) * (star (a j x1) * star (c j)) * (d k * u k x1 * v k x2) =
      star (c j) * d k * (star (a j x1) * u k x1) * (star (b j x2) * v k x2) := by intros; ring
  simp only [step]
  exact (Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => Finset.sum_comm).trans <|
    (Finset.sum_congr rfl fun x1 _ => Finset.sum_comm).trans <|
    Finset.sum_comm.trans <|
    (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x1 _ => Finset.sum_comm).trans <|
    (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans <|
    (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm)

lemma vnorm_sq_inner (w : κ → ℂ) : vnorm w ^ 2 = (inner w w).re := by
  rw [vnorm_sq]
  unfold CollectivityEntanglement.inner
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp

lemma norm_tensor1 {r : ℕ} (c : Fin r → ℝ) (a : Fin r → κ1 → ℂ)
    (ha : ∀ j j', inner (a j) (a j') = if j = j' then 1 else 0) (v : Fin r → κ2 → ℂ) :
    vnorm (fun x : κ1 × κ2 => ∑ j, (c j : ℂ) * a j x.1 * v j x.2) ^ 2 =
      ∑ j, c j ^ 2 * vnorm (v j) ^ 2 := by
  rw [vnorm_sq_inner, inner_tensor]
  simp only [ha]
  have e : ∀ j, ∑ k, star ((c j : ℂ)) * (c k : ℂ) * (if j = k then (1 : ℂ) else 0) *
      inner (v j) (v k) = (c j : ℂ) ^ 2 * inner (v j) (v j) := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]; simp only [Complex.star_def, Complex.conj_ofReal]; ring
    · intro k _ hk; rw [if_neg (Ne.symm hk)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [e]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [vnorm_sq_inner]
  have : ((c j : ℂ) ^ 2 * inner (v j) (v j)).re = c j ^ 2 * (inner (v j) (v j)).re := by
    rw [show (c j : ℂ) ^ 2 = ((c j ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [this]

lemma norm_tensor2 {r : ℕ} (c : Fin r → ℝ) (u : Fin r → κ1 → ℂ) (b : Fin r → κ2 → ℂ)
    (hb : ∀ j j', inner (b j) (b j') = if j = j' then 1 else 0) :
    vnorm (fun x : κ1 × κ2 => ∑ j, (c j : ℂ) * u j x.1 * b j x.2) ^ 2 =
      ∑ j, c j ^ 2 * vnorm (u j) ^ 2 := by
  rw [vnorm_sq_inner, inner_tensor]
  simp only [hb]
  have e : ∀ j, ∑ k, star ((c j : ℂ)) * (c k : ℂ) * inner (u j) (u k) *
      (if j = k then (1 : ℂ) else 0) = (c j : ℂ) ^ 2 * inner (u j) (u j) := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]; simp only [Complex.star_def, Complex.conj_ofReal]; ring
    · intro k _ hk; rw [if_neg (Ne.symm hk)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [e]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [vnorm_sq_inner]
  have : ((c j : ℂ) ^ 2 * inner (u j) (u j)).re = c j ^ 2 * (inner (u j) (u j)).re := by
    rw [show (c j : ℂ) ^ 2 = ((c j ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [this]

lemma inner_add_left' (u v w : κ → ℂ) :
    inner (fun x => u x + v x) w = inner u w + inner v w := by
  unfold CollectivityEntanglement.inner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [star_add]; ring

lemma inner_add_right' (u v w : κ → ℂ) :
    inner u (fun x => v x + w x) = inner u v + inner u w := by
  unfold CollectivityEntanglement.inner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma inner_sum_right' {r : ℕ} (z : κ → ℂ) (c : Fin r → ℂ) (b : Fin r → κ → ℂ) :
    inner z (fun x => ∑ k, c k * b k x) = ∑ k, c k * inner z (b k) := by
  unfold CollectivityEntanglement.inner
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

lemma inner_sum_left' {r : ℕ} (z : κ → ℂ) (c : Fin r → ℂ) (b : Fin r → κ → ℂ) :
    inner (fun x => ∑ k, c k * b k x) z = ∑ k, star (c k) * inner (b k) z := by
  unfold CollectivityEntanglement.inner
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

lemma inner_conj' (u v : κ → ℂ) : inner u v = star (inner v u) := by
  unfold CollectivityEntanglement.inner
  rw [star_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [star_mul, star_star, mul_comm]

/-- Bessel's inequality for an orthonormal family. -/
lemma bessel {r : ℕ} (b : Fin r → κ → ℂ) (hb : ∀ j j', inner (b j) (b j') = if j = j' then 1 else 0)
    (w : κ → ℂ) : ∑ k, ‖inner (b k) w‖ ^ 2 ≤ vnorm w ^ 2 := by
  set z : κ → ℂ := fun x => w x - ∑ k, inner (b k) w * b k x with hz
  have hinner_bz : ∀ k, inner (b k) z = 0 := by
    intro k
    unfold CollectivityEntanglement.inner at hb ⊢
    simp only [hz, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ x, star (b k x) * (inner (b l) w * b l x) = inner (b l) w * (if k = l then 1 else 0) := by
      intro l
      rw [← hb k l, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    simp only [this]
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl, mul_one]; unfold CollectivityEntanglement.inner; ring
    · intro l _ hl; rw [if_neg (Ne.symm hl), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw : w = fun x => z x + ∑ k, inner (b k) w * b k x := by
    funext x; simp [hz]
  have hnorm : vnorm w ^ 2 = vnorm z ^ 2 + ∑ k, ‖inner (b k) w‖ ^ 2 := by
    rw [vnorm_sq_inner, vnorm_sq_inner]
    conv_lhs => rw [hw]
    rw [inner_add_left', inner_add_right', inner_add_right', inner_sum_right', inner_sum_left',
      inner_sum_left']
    have h1 : ∀ k, inner z (b k) = 0 := by
      intro k; rw [inner_conj', hinner_bz k, star_zero]
    simp only [h1, hinner_bz, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    simp only [inner_sum_right', hb]
    have e : ∀ k, star (inner (b k) w) * ∑ l, inner (b l) w * (if k = l then (1 : ℂ) else 0) =
        ((‖inner (b k) w‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [Finset.sum_eq_single k]
      · rw [if_pos rfl, mul_one, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      · intro l _ hl; rw [if_neg (Ne.symm hl), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [e]
    rw [Complex.add_re, Complex.re_sum]
    congr 1
  rw [hnorm]
  have := sq_nonneg (vnorm z)
  linarith

lemma inner_smul_right' (z y : κ → ℂ) (c : ℂ) : inner z (fun x => c * y x) = c * inner z y := by
  unfold CollectivityEntanglement.inner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma inner_sub_right' (z u v : κ → ℂ) : inner z (fun x => u x - v x) = inner z u - inner z v := by
  unfold CollectivityEntanglement.inner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma inner_mulVec_adj (u v : κ → ℂ) (M : Matrix κ κ ℂ) :
    inner u (M *ᵥ v) = inner (Mᴴ *ᵥ u) v := by
  unfold CollectivityEntanglement.inner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul, star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

lemma vnorm_of_unit (v : κ → ℂ) (h : inner v v = 1) : vnorm v = 1 := by
  have h2 : vnorm v ^ 2 = 1 := by rw [vnorm_sq_inner, h]; simp
  have h0 := vnorm_nonneg v
  nlinarith [sq_nonneg (vnorm v - 1), sq_nonneg (vnorm v + 1)]

end A4CL10

open A4CL10 in
/-- Lemma 10 (Supplementary p. 40, PDF 55). -/
theorem solution {κ1 κ2 π : Type*} [Fintype κ1] [DecidableEq κ1] [Fintype κ2] [DecidableEq κ2]
    [Fintype π] (r : ℕ) (hr : 1 ≤ r) (e : Fin r → κ1 → ℂ) (φ : Fin r → κ2 → ℂ) (lams : Fin r → ℝ)
    (he : ∀ j j', inner (e j) (e j') = if j = j' then 1 else 0)
    (hφ : ∀ j j', inner (φ j) (φ j') = if j = j' then 1 else 0) (hlam : ∀ j, 0 ≤ lams j)
    (ω : κ1 × κ2 → ℂ) (hω : vnorm ω = 1)
    (hdec : ω = fun x => ∑ j, (lams j : ℂ) * e j x.1 * φ j x.2)
    (A : π → Matrix κ1 κ1 ℂ) (B : π → Matrix κ2 κ2 ℂ) (hB : ∀ p, (B p).IsHermitian) (κc : ℝ)
    (hA : ∀ c : π → ℂ, opNorm (∑ p, c p • A p) ≤ κc * Real.sqrt (∑ p, ‖c p‖ ^ 2)) :
    let P : Matrix κ1 κ1 ℂ := ketbra (e ⟨0, hr⟩) (e ⟨0, hr⟩)
    let Q : Matrix κ1 κ1 ℂ := 1 - P
    ‖∑ p, expect (Matrix.kronecker (P * A p * Q) (B p)) ω‖ ≤
      κc * vnorm (Matrix.kronecker Q (1 : Matrix κ2 κ2 ℂ) *ᵥ ω) *
        Real.sqrt (∑ p, vnorm (Matrix.kronecker (1 : Matrix κ1 κ1 ℂ) (B p) *ᵥ ω) ^ 2) := by
  intro P Q
  set j0 : Fin r := ⟨0, hr⟩ with hj0
  have hPv : ∀ v : κ1 → ℂ, P *ᵥ v = fun x => inner (e j0) v * e j0 x := by
    intro v
    funext x
    simp only [P, ketbra, Matrix.mulVec, dotProduct, CollectivityEntanglement.inner, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  have hQv : ∀ v : κ1 → ℂ, Q *ᵥ v = fun x => v x - inner (e j0) v * e j0 x := by
    intro v
    simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, hPv]
    rfl
  have hterm : ∀ (M : Matrix κ1 κ1 ℂ) (j k : Fin r), inner (e j) ((P * M * Q) *ᵥ e k) =
      if j = j0 ∧ k ≠ j0 then inner (e j0) (M *ᵥ e k) else 0 := by
    intro M j k
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv, inner_smul_right', he j j0, hQv,
      he j0 k]
    by_cases hj : j = j0
    · by_cases hk : k = j0
      · subst hk
        rw [if_pos rfl, if_pos hj, if_neg (fun h => h.2 rfl)]
        have : (fun x => e j0 x - 1 * e j0 x) = fun _ => (0 : ℂ) := by funext x; ring
        rw [this]
        have hz : M *ᵥ (fun _ => (0 : ℂ)) = 0 := by
          funext x; simp [Matrix.mulVec, dotProduct]
        rw [hz]
        simp [CollectivityEntanglement.inner]
      · rw [if_neg (fun h => hk h.symm), if_pos hj, if_pos ⟨hj, hk⟩]
        have : (fun x => e k x - 0 * e j0 x) = e k := by funext x; ring
        rw [this, mul_one]
    · rw [if_neg hj, if_neg (show ¬(j = j0 ∧ k ≠ j0) from fun h => hj h.1), mul_zero]
  -- the expectation values
  have hexp : ∀ p, expect (Matrix.kronecker (P * A p * Q) (B p)) ω =
      ∑ k, (if k = j0 then 0 else ((lams j0 : ℂ) * (lams k : ℂ)) *
        (inner (e j0) (A p *ᵥ e k) * inner (φ j0) (B p *ᵥ φ k))) := by
    intro p
    rw [hdec]
    unfold expect
    rw [kron_mulVec, inner_tensor]
    simp only [hterm]
    rw [Finset.sum_eq_single j0]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hk : k = j0
      · rw [if_pos hk, if_neg (fun h => h.2 hk)]; ring
      · rw [if_neg hk, if_pos ⟨rfl, hk⟩]
        simp only [Complex.star_def, Complex.conj_ofReal]
        ring
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg (fun h => hj h.1)]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  -- the degenerate case without operators
  by_cases hπ : IsEmpty π
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero, Real.sqrt_zero, mul_zero]
    exact le_rfl
  rw [not_isEmpty_iff] at hπ
  obtain ⟨p0⟩ := hπ
  have hκ : 0 ≤ κc := by
    have h := hA (fun p => if p = p0 then 1 else 0)
    have hs : ∑ p, (if p = p0 then (1 : ℂ) else 0) • A p = A p0 := by
      rw [Finset.sum_eq_single p0]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hn : ∑ p, ‖(if p = p0 then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single p0]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs, hn, Real.sqrt_one, mul_one] at h
    exact le_trans (opNorm_nonneg' _) h
  -- notation
  set a : π → Fin r → ℂ := fun p k => inner (e j0) (A p *ᵥ e k) with ha
  set b : π → Fin r → ℂ := fun p k => inner (φ j0) (B p *ᵥ φ k) with hb
  set f : Fin r → ℝ := fun k => if k = j0 then 0 else lams k with hf
  set sk : Fin r → ℝ := fun k => Real.sqrt (∑ p, ‖b p k‖ ^ 2) with hsk
  have hsum : ∑ p, expect (Matrix.kronecker (P * A p * Q) (B p)) ω =
      ∑ k, ((lams j0 : ℂ) * (f k : ℂ)) * inner (e j0) ((∑ p, b p k • A p) *ᵥ e k) := by
    simp only [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hlin : inner (e j0) ((∑ p, b p k • A p) *ᵥ e k) = ∑ p, b p k * a p k := by
      rw [Matrix.sum_mulVec]
      simp only [Matrix.smul_mulVec]
      unfold CollectivityEntanglement.inner
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [ha, CollectivityEntanglement.inner, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    rw [hlin]
    by_cases hk : k = j0
    · simp [hk, hf]
    · simp only [if_neg hk, hf, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [ha, hb]
      ring
  have hunit : ∀ k, vnorm (e k) = 1 := fun k => vnorm_of_unit _ (by rw [he k k, if_pos rfl])
  have hunitφ : ∀ k, vnorm (φ k) = 1 := fun k => vnorm_of_unit _ (by rw [hφ k k, if_pos rfl])
  have hterm_le : ∀ k, ‖inner (e j0) ((∑ p, b p k • A p) *ᵥ e k)‖ ≤ κc * sk k := by
    intro k
    refine le_trans (norm_inner_le _ _) ?_
    rw [hunit j0, one_mul]
    refine le_trans (vnorm_mulVec_le _ _) ?_
    rw [hunit k, mul_one]
    exact hA _
  have hf0 : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; split_ifs; exact le_rfl; exact hlam k
  have hsk0 : ∀ k, 0 ≤ sk k := fun k => Real.sqrt_nonneg _
  have hbound1 : ‖∑ p, expect (Matrix.kronecker (P * A p * Q) (B p)) ω‖ ≤
      lams j0 * κc * ∑ k, f k * sk k := by
    rw [hsum]
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hlam j0), abs_of_nonneg (hf0 k)]
    calc lams j0 * f k * ‖inner (e j0) ((∑ p, b p k • A p) *ᵥ e k)‖
        ≤ lams j0 * f k * (κc * sk k) :=
          mul_le_mul_of_nonneg_left (hterm_le k) (mul_nonneg (hlam j0) (hf0 k))
      _ = lams j0 * κc * (f k * sk k) := by ring
  -- Cauchy–Schwarz over k
  have hCS : ∑ k, f k * sk k ≤ Real.sqrt (∑ k, f k ^ 2) * Real.sqrt (∑ k, sk k ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  -- the norm of the off-diagonal part
  have hQω : vnorm (Matrix.kronecker Q (1 : Matrix κ2 κ2 ℂ) *ᵥ ω) ^ 2 = ∑ k, f k ^ 2 := by
    rw [hdec, kron_mulVec]
    simp only [Matrix.one_mulVec]
    rw [norm_tensor2 lams (fun k => Q *ᵥ e k) φ hφ]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hQv, he j0 k]
    by_cases hk : k = j0
    · subst hk
      rw [if_pos rfl]
      have : (fun x => e j0 x - 1 * e j0 x) = fun _ => (0 : ℂ) := by funext x; ring
      rw [this]
      simp [hf, vnorm]
    · rw [if_neg (fun h => hk h.symm)]
      have : (fun x => e k x - 0 * e j0 x) = e k := by funext x; ring
      rw [this, hunit k]
      simp [hf, hk]
  -- Bessel
  have hBess : ∑ k, sk k ^ 2 ≤ ∑ p, vnorm (B p *ᵥ φ j0) ^ 2 := by
    have e1 : ∑ k, sk k ^ 2 = ∑ p, ∑ k, ‖b p k‖ ^ 2 := by
      simp only [hsk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun p _ => sq_nonneg _))]
    rw [e1]
    refine Finset.sum_le_sum (fun p _ => ?_)
    have e2 : ∀ k, ‖b p k‖ = ‖inner (φ k) (B p *ᵥ φ j0)‖ := by
      intro k
      simp only [hb]
      rw [inner_mulVec_adj, (hB p).eq, inner_conj', norm_star]
    simp only [e2]
    exact bessel φ hφ _
  -- the norms of `B_p ω`
  have hBω : ∀ p, lams j0 ^ 2 * vnorm (B p *ᵥ φ j0) ^ 2 ≤
      vnorm (Matrix.kronecker (1 : Matrix κ1 κ1 ℂ) (B p) *ᵥ ω) ^ 2 := by
    intro p
    rw [hdec, kron_mulVec]
    simp only [Matrix.one_mulVec]
    rw [norm_tensor1 lams e he (fun k => B p *ᵥ φ k)]
    exact Finset.single_le_sum (f := fun k => lams k ^ 2 * vnorm (B p *ᵥ φ k) ^ 2)
      (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j0)
  have hfin : lams j0 * Real.sqrt (∑ p, vnorm (B p *ᵥ φ j0) ^ 2) ≤
      Real.sqrt (∑ p, vnorm (Matrix.kronecker (1 : Matrix κ1 κ1 ℂ) (B p) *ᵥ ω) ^ 2) := by
    rw [← Real.sqrt_sq (hlam j0), ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => hBω p)
  -- combine
  have hQn : Real.sqrt (∑ k, f k ^ 2) = vnorm (Matrix.kronecker Q (1 : Matrix κ2 κ2 ℂ) *ᵥ ω) := by
    rw [← hQω, Real.sqrt_sq (vnorm_nonneg _)]
  calc ‖∑ p, expect (Matrix.kronecker (P * A p * Q) (B p)) ω‖
      ≤ lams j0 * κc * ∑ k, f k * sk k := hbound1
    _ ≤ lams j0 * κc * (Real.sqrt (∑ k, f k ^ 2) * Real.sqrt (∑ k, sk k ^ 2)) :=
        mul_le_mul_of_nonneg_left hCS (mul_nonneg (hlam j0) hκ)
    _ ≤ lams j0 * κc * (Real.sqrt (∑ k, f k ^ 2) * Real.sqrt (∑ p, vnorm (B p *ᵥ φ j0) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hlam j0) hκ)
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact Real.sqrt_le_sqrt hBess
    _ = κc * Real.sqrt (∑ k, f k ^ 2) * (lams j0 * Real.sqrt (∑ p, vnorm (B p *ᵥ φ j0) ^ 2)) := by
        ring
    _ ≤ κc * Real.sqrt (∑ k, f k ^ 2) *
          Real.sqrt (∑ p, vnorm (Matrix.kronecker (1 : Matrix κ1 κ1 ℂ) (B p) *ᵥ ω) ^ 2) :=
        mul_le_mul_of_nonneg_left hfin (mul_nonneg hκ (Real.sqrt_nonneg _))
    _ = _ := by rw [hQn]
