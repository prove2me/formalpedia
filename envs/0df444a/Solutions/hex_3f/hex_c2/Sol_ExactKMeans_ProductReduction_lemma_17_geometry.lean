-- Prove2me | solution 1 for ExactKMeans.ProductReduction.lemma_17_geometry
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-29T10:36:18.933434+00:00
-- url     : https://prove2.me/submissions/03d5344b-96b7-484d-8ec6-9c2a1f343562

import Definitions.hex_27.hex_eb.Def_ExactKMeans_ProductReduction_Placement
import Theorems.hex_8b.hex_e8.Thm_ExactKMeans_ProductReduction_local_frame_orthonormal
import Theorems.hex_d3.hex_ae.Thm_ExactKMeans_ProductReduction_key_distinct_core
import Theorems.hex_e2.hex_71.Thm_ExactKMeans_ProductReduction_key_distinct_bounds

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)

/-! ### Inner products in one local frame -/
section frame
variable (i : Fin p.a)

lemma rotp_LP (j k : Fin p.b) (x : ℝ) :
    inner ℝ (rotp p.alpha x (localE p i j) (localEP p i j)) (localEP p i k) =
      if j = k then Real.cos (2 * x * p.alpha) else 0 := by
  obtain ⟨hE, hP, hEP, -, -⟩ := local_frame_orthonormal p i
  simp only [rotp, inner_add_left, real_inner_smul_left, hP, hEP]
  split_ifs <;> ring

lemma rotp_rotp (j k : Fin p.b) (x y : ℝ) :
    inner ℝ (rotp p.alpha x (localE p i j) (localEP p i j))
      (rotp p.alpha y (localE p i k) (localEP p i k)) =
      if j = k then Real.cos (2 * x * p.alpha - 2 * y * p.alpha) else 0 := by
  obtain ⟨hE, hP, hEP, -, -⟩ := local_frame_orthonormal p i
  have hPE : ∀ j k, inner ℝ (localEP p i j) (localE p i k) = 0 := fun j k => by
    rw [real_inner_comm]; exact hEP k j
  simp only [rotp, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hE, hP, hEP, hPE]
  split_ifs
  · rw [Real.cos_sub]; ring
  · ring

lemma rotp_rot (j k : Fin p.b) (x y : ℝ) :
    inner ℝ (rotp p.alpha x (localE p i j) (localEP p i j))
      (rot p.alpha y (localE p i k) (localEP p i k)) =
      if j = k then Real.sin (2 * y * p.alpha - 2 * x * p.alpha) else 0 := by
  obtain ⟨hE, hP, hEP, -, -⟩ := local_frame_orthonormal p i
  have hPE : ∀ j k, inner ℝ (localEP p i j) (localE p i k) = 0 := fun j k => by
    rw [real_inner_comm]; exact hEP k j
  simp only [rotp, rot, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hE, hP, hEP, hPE]
  split_ifs
  · rw [Real.sin_sub]; ring
  · ring

lemma rotp_norm (j : Fin p.b) (x : ℝ) : ‖rotp p.alpha x (localE p i j) (localEP p i j)‖ = 1 := by
  have h := rotp_rotp p i j j x x
  rw [if_pos rfl, sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  have := norm_nonneg (rotp p.alpha x (localE p i j) (localEP p i j))
  nlinarith

end frame

/-! ### Size facts -/

lemma N_ge : 2 * p.t ≤ p.N ∧ p.a ≤ p.N ∧ 6 ≤ p.N := by
  have ht := p.t_ge
  have hq := p.q_ge
  refine ⟨by unfold Parameters.N; exact Nat.mul_le_mul_right p.t hq, ?_, ?_⟩
  · unfold Parameters.N
    calc p.a = p.a * 1 * 1 := by ring
      _ ≤ p.a * p.b * p.t := Nat.mul_le_mul (Nat.mul_le_mul_left _ p.b_pos) (by omega)
  · unfold Parameters.N; nlinarith

lemma delta_small : (1 + (p.t : ℝ)) * p.delta ≤ p.N * p.delta ∧
    (1 + (p.t : ℝ)) * p.delta ≤ 1 / p.N := by
  obtain ⟨h1, -, h6⟩ := N_ge p
  have hN1 : (1 + (p.t : ℝ)) ≤ p.N := by
    have : (2 * p.t : ℝ) ≤ p.N := by exact_mod_cast h1
    have : (3 : ℝ) ≤ p.t := by exact_mod_cast p.t_ge
    linarith
  have hN : (6 : ℝ) ≤ p.N := by exact_mod_cast h6
  have hd : 0 < p.delta := by unfold Parameters.delta; positivity
  refine ⟨mul_le_mul_of_nonneg_right hN1 hd.le, ?_⟩
  unfold Parameters.delta
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 + (p.t : ℝ)) * p.N ≤ (p.N : ℝ) ^ 2 := by nlinarith
  have h3 : (p.N : ℝ) ^ 2 ≤ (p.N : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith

lemma delta_pos : 0 < p.delta := by
  have : (6 : ℝ) ≤ p.N := by exact_mod_cast (N_ge p).2.2
  unfold Parameters.delta; positivity

/-! ### The same-selector key pair -/
section same
variable (v : Candidate p) (h : v.1.1.1.1 = v.1.2.1.1)
include h

lemma j_ne : v.1.1.1.2 ≠ v.1.2.1.2 := by
  intro hj
  have := v.2
  unfold colorRank at this
  rw [h, hj] at this
  exact lt_irrefl _ this

/-- The offset `key − O_i` in the same-selector case. -/
lemma key_same (sg : Bool) : key p v sg - origin p v.1.1.1.1 =
    (sign sg * p.delta) • rotp p.alpha (stateValue p v.1.1.2)
        (localE p v.1.1.1.1 v.1.1.1.2) (localEP p v.1.1.1.1 v.1.1.1.2) -
      ((p.t : ℝ) * p.delta) • rotp p.alpha (stateValue p v.1.2.2)
        (localE p v.1.1.1.1 v.1.2.1.2) (localEP p v.1.1.1.1 v.1.2.1.2) := by
  rw [key, if_pos h, ← h]
  abel

lemma offset_norm (sg : Bool) :
    ‖key p v sg - origin p v.1.1.1.1‖ ≤ (1 + (p.t : ℝ)) * p.delta := by
  have hd := delta_pos p
  rw [key_same p v h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, rotp_norm, rotp_norm, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [abs_mul, abs_of_pos hd, Nat.abs_cast, mul_one]
  have : |sign sg| = 1 := by cases sg <;> simp [sign]
  rw [this]; linarith

lemma same_equations (sg : Bool) : KeyEquations p v sg (key p v sg) := by
  set i := v.1.1.1.1 with hi
  have hj := j_ne p v h
  have hj' : v.1.2.1.2 ≠ v.1.1.1.2 := fun e => hj e.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key_same p v h, inner_sub_left, real_inner_smul_left, real_inner_smul_left, rotp_rotp,
      rotp_rotp, if_pos rfl, if_neg hj', sub_self, Real.cos_zero]
    ring
  · show inner ℝ (key p v sg - origin p v.1.2.1.1) _ = _
    rw [← h, key_same p v h, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    rw [show v.1.2.1 = (i, v.1.2.1.2) from Prod.ext h.symm rfl]
    simp only
    rw [rotp_rotp, rotp_rotp, if_neg hj, if_pos rfl, sub_self, Real.cos_zero, sub_self]
    ring
  · intro i0 j hi0 hc hc'
    have hi : i0 = i := by rcases hi0 with h0 | h0; exacts [h0, h0.trans h.symm]
    subst hi
    have h1 : v.1.1.1.2 ≠ j := fun e => hc (Prod.ext rfl e.symm)
    have h2 : v.1.2.1.2 ≠ j := fun e => hc' (Prod.ext h e.symm)
    rw [key_same p v h, inner_sub_left, real_inner_smul_left, real_inner_smul_left, rotp_LP,
      rotp_LP, if_neg h1, if_neg h2]
    ring
  · -- equidistance from the two designated centres of the common selector
    set W := ∑ j, rot p.alpha (stateValue p (targetStates p v i j)) (localE p i j) (localEP p i j)
      with hWdef
    have hc : (i, v.1.1.1.2) = v.1.1.1 := rfl
    have hc' : (i, v.1.2.1.2) = v.1.2.1 := Prod.ext h rfl
    have hs1 : targetStates p v i v.1.1.1.2 = v.1.1.2 := by unfold targetStates; rw [if_pos hc]
    have hs2 : targetStates p v i v.1.2.1.2 = v.1.2.2 := by
      have : (i, v.1.2.1.2) ≠ v.1.1.1 := fun e => hj (by rw [← e])
      unfold targetStates; rw [if_neg this, if_pos hc']
    have hW : inner ℝ (key p v sg - origin p i) W = 0 := by
      rw [key_same p v h, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hWdef,
        inner_sum, inner_sum]
      simp only [← hi]
      simp_rw [rotp_rot]
      rw [sum_ite_eq, sum_ite_eq, if_pos (mem_univ _), if_pos (mem_univ _), hs1, hs2]
      simp
    have hf : designated p v (targetStates p v) false = origin p i + (sign false * p.r / Real.sqrt p.b) • W := rfl
    have ht : designated p v (targetStates p v) true = origin p i + (sign true * p.r / Real.sqrt p.b) • W := by
      simp only [designated, if_true, reference, hWdef]; rw [← h]
    have e1 : key p v sg - designated p v (targetStates p v) false =
        (key p v sg - origin p i) + (p.r / Real.sqrt p.b) • W := by
      rw [hf]; simp only [sign, Bool.false_eq_true, if_false, neg_mul, one_mul, neg_div, neg_smul]; abel
    have e2 : key p v sg - designated p v (targetStates p v) true =
        (key p v sg - origin p i) - (p.r / Real.sqrt p.b) • W := by
      rw [ht]; simp only [sign, if_true, one_mul]; abel
    rw [e1, e2, norm_add_sq_real (key p v sg - origin p i), norm_sub_sq_real (key p v sg - origin p i),
      real_inner_smul_right, hW]
    ring

end same

lemma axis_norm : ‖axis p‖ = 1 := by
  have h := (local_frame_orthonormal p ⟨0, p.a_pos⟩).2.2.2.2
  rw [real_inner_self_eq_norm_sq] at h
  have := norm_nonneg (axis p); nlinarith

lemma origin_axis (i : Fin p.a) : inner ℝ (origin p i) (axis p) = 4 * ((i.val : ℝ) + 1) := by
  have h := (local_frame_orthonormal p i).2.2.2.2
  rw [origin, real_inner_smul_left, h, mul_one]

/-- Key bounds from a small offset to one origin lying on the axis. -/
lemma bounds_of_offset (i : Fin p.a) (x : E p.d) (ε c : ℝ) (hx : ‖x - origin p i‖ ≤ ε)
    (hc : 4 * ((i.val : ℝ) + 1) = c) :
    ‖x - (inner ℝ x (axis p)) • axis p‖ ≤ ε ∧ |inner ℝ x (axis p) - c| ≤ ε := by
  have ha := axis_norm p
  set w := x - origin p i
  have hxw : x = origin p i + w := by simp [w]
  have hwa : |inner ℝ w (axis p)| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm w (axis p); rwa [ha, mul_one] at this
  constructor
  · have hO : origin p i - (inner ℝ (origin p i) (axis p)) • axis p = 0 := by
      rw [origin_axis, origin]; simp
    have e : x - (inner ℝ x (axis p)) • axis p = w - (inner ℝ w (axis p)) • axis p := by
      rw [hxw, inner_add_left, add_smul]
      rw [show origin p i + w - ((inner ℝ (origin p i) (axis p)) • axis p + (inner ℝ w (axis p)) • axis p)
        = (origin p i - (inner ℝ (origin p i) (axis p)) • axis p) + (w - (inner ℝ w (axis p)) • axis p) by abel,
        hO, zero_add]
    rw [e]
    have hsq : ‖w - (inner ℝ w (axis p)) • axis p‖ ^ 2 = ‖w‖ ^ 2 - (inner ℝ w (axis p)) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, ha, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have h1 : ‖w - (inner ℝ w (axis p)) • axis p‖ ≤ ‖w‖ := by
      have h0 := norm_nonneg (w - (inner ℝ w (axis p)) • axis p)
      nlinarith [sq_nonneg (inner ℝ w (axis p)), norm_nonneg w]
    exact h1.trans hx
  · rw [hxw, inner_add_left, origin_axis, hc]
    simp only [add_sub_cancel_left]
    exact hwa.trans hx

/-- The geometric clauses of Lemma 17 for a same-selector candidate. -/
theorem same_selector (v : Candidate p) (h : v.1.1.1.1 = v.1.2.1.1) :
    KeyPair p v (key p v true) (key p v false) ∧
    (∀ yz, ‖key p v yz‖ ≤ (p.N : ℝ) ^ 3) ∧
    ∀ yz, ‖key p v yz - origin p v.1.1.1.1‖ ≤ p.N * p.delta := by
  obtain ⟨hd1, hd2⟩ := delta_small p
  have hd := delta_pos p
  obtain ⟨-, haN, h6⟩ := N_ge p
  have hN6 : (6 : ℝ) ≤ p.N := by exact_mod_cast h6
  have hN3 : (p.N : ℝ) ≤ (p.N : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h36 : 36 * (p.N : ℝ) ≤ (p.N : ℝ) ^ 3 := by
    have h2 : 36 ≤ (p.N : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ p.N)
    rw [show (p.N : ℝ) ^ 3 = (p.N : ℝ) ^ 2 * p.N by ring]; linarith
  have hc : 4 * ((v.1.1.1.1.val : ℝ) + 1) = 2 * ((v.1.1.1.1.val : ℝ) + 1 + (v.1.2.1.1.val : ℝ) + 1) := by
    rw [h]; ring
  have hbd : ∀ yz, KeyBounds p v (key p v yz) := by
    intro yz
    obtain ⟨b1, b2⟩ := bounds_of_offset p v.1.1.1.1 (key p v yz) _ _ (offset_norm p v h yz) hc
    refine ⟨b1.trans ?_, b2.trans hd2⟩
    rw [h, show p.delta + ((v.1.2.1.1.val : ℕ) : ℝ) - ((v.1.2.1.1.val : ℕ) : ℝ) = p.delta by ring]
    exact hd1.trans (mul_le_mul_of_nonneg_right hN3 hd.le)
  refine ⟨⟨same_equations p v h true, same_equations p v h false, hbd true, hbd false⟩, ?_,
    fun yz => (offset_norm p v h yz).trans hd1⟩
  intro yz
  have h1 := offset_norm p v h yz
  have h2 : ‖origin p v.1.1.1.1‖ = 4 * ((v.1.1.1.1.val : ℝ) + 1) := by
    rw [origin, norm_smul, axis_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h3 : ((v.1.1.1.1.val : ℝ) + 1) ≤ p.a := by exact_mod_cast v.1.1.1.1.isLt
  have h4 : (p.a : ℝ) ≤ p.N := by exact_mod_cast haN
  have h5 : (1 + (p.t : ℝ)) * p.delta ≤ 1 := hd2.trans (by rw [div_le_one (by linarith)]; linarith)
  calc ‖key p v yz‖ = ‖origin p v.1.1.1.1 + (key p v yz - origin p v.1.1.1.1)‖ := by abel_nf
    _ ≤ ‖origin p v.1.1.1.1‖ + ‖key p v yz - origin p v.1.1.1.1‖ := norm_add_le _ _
    _ ≤ (p.N : ℝ) ^ 3 := by rw [h2]; linarith

end KMeansL17


theorem solution :
    ∀ (p : Parameters) (v : Candidate p),
      KeyPair p v (key p v true) (key p v false) ∧
      (∀ yz, ‖key p v yz‖ ≤ (p.N : ℝ)^3) ∧
      (∀ yz (i : Fin p.a), (i = v.1.1.1.1 ∨ i = v.1.2.1.1) →
        (v.1.1.1.1 < v.1.2.1.1 → ‖key p v yz - origin p i‖ ≤
          13 * (p.a : ℝ)^2 * Real.sqrt p.b * ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val)) ∧
        (v.1.1.1.1 = v.1.2.1.1 → ‖key p v yz - origin p i‖ ≤ p.N * p.delta)) := by
  intro p v
  rcases lt_or_eq_of_le (show v.1.1.1.1.val ≤ v.1.2.1.1.val from by
      have := v.2; unfold colorRank at this
      by_contra h; push_neg at h
      have : v.1.2.1.1.val * p.b + p.b ≤ v.1.1.1.1.val * p.b := by
        calc v.1.2.1.1.val * p.b + p.b = (v.1.2.1.1.val + 1) * p.b := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ h
      have := v.1.2.1.2.isLt; omega) with hlt | heq
  · have hlt' : v.1.1.1.1 < v.1.2.1.1 := hlt
    have hne : v.1.1.1.1 ≠ v.1.2.1.1 := ne_of_lt hlt'
    obtain ⟨hk, -, -⟩ := key_distinct_core p v hlt'
    have hb := fun sg => key_distinct_bounds p v hlt' sg (key p v sg) (hk sg)
    refine ⟨⟨hk true, hk false, (hb true).1, (hb false).1⟩, fun yz => (hb yz).2.1, ?_⟩
    intro yz i hi
    exact ⟨fun _ => (hb yz).2.2 i hi, fun h => absurd h hne⟩
  · have heq' : v.1.1.1.1 = v.1.2.1.1 := Fin.ext heq
    obtain ⟨h1, h2, h3⟩ := KMeansL17.same_selector p v heq'
    refine ⟨h1, h2, fun yz i hi => ⟨fun h => absurd h (by rw [heq']; exact lt_irrefl _), fun _ => ?_⟩⟩
    rcases hi with hi | hi
    · rw [hi]; exact h3 yz
    · rw [hi, ← heq']; exact h3 yz
