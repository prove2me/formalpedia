-- Prove2me | solution 1 for CollectivityEntanglement.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:49:57.517525+00:00
-- url     : https://prove2.me/submissions/cb31981e-61a7-4861-876c-c760a5496e54

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

open CollectivityEntanglement
open Classical

namespace L1Aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

theorem siteOp_mul_apply (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (M : Op dims)
    (x y : Cfg dims) :
    (siteOp i u * M) x y = ∑ s, u (x i) s * M (Function.update x i s) y := by
  rw [Matrix.mul_apply]
  have hinj : Function.Injective (fun s : Fin (dims i) => Function.update x i s) := by
    intro a b h; simpa using congrFun h i
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun s => Function.update x i s))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [siteOp]
    rw [if_pos]
    · simp
    · intro j hj; rw [Function.update_of_ne hj]
  · intro z _ hz
    simp only [siteOp]
    rw [if_neg, zero_mul]
    intro h; apply hz
    refine Finset.mem_image.mpr ⟨z i, Finset.mem_univ _, ?_⟩
    funext j; by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact (h j hj)

theorem mul_siteOp_apply (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (M : Op dims)
    (x y : Cfg dims) :
    (M * siteOp i u) x y = ∑ s, M x (Function.update y i s) * u s (y i) := by
  rw [Matrix.mul_apply]
  have hinj : Function.Injective (fun s : Fin (dims i) => Function.update y i s) := by
    intro a b h; simpa using congrFun h i
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun s => Function.update y i s))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [siteOp]
    rw [if_pos]
    · simp
    · intro j hj; rw [Function.update_of_ne hj]
  · intro z _ hz
    simp only [siteOp]
    rw [if_neg, mul_zero]
    intro h; apply hz
    refine Finset.mem_image.mpr ⟨z i, Finset.mem_univ _, ?_⟩
    funext j; by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact (h j hj).symm

theorem siteOp_mul_siteOp (i : ι) (u v : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i u * siteOp i v = siteOp (dims := dims) i (u * v) := by
  ext x y
  rw [siteOp_mul_apply]
  simp only [siteOp]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [if_pos h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_pos]
    · simp
    · intro j hj; rw [Function.update_of_ne hj]; exact h j hj
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg, mul_zero]
    intro h'; apply h; intro j hj; have := h' j hj; rwa [Function.update_of_ne hj] at this

theorem siteOp_one (i : ι) : siteOp (dims := dims) i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exfalso; apply hxy; funext j; by_cases hj : j = i
      · subst hj; exact h2
      · exact h1 j hj
    · rfl
    · rfl

theorem siteOp_sub (i : ι) (u v : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp (dims := dims) i (u - v) = siteOp i u - siteOp i v := by
  ext x y
  simp only [siteOp, Matrix.sub_apply]
  split_ifs <;> simp

theorem siteOp_conjTranspose (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    (siteOp (dims := dims) i u)ᴴ = siteOp i uᴴ := by
  ext x y
  simp only [siteOp, Matrix.conjTranspose_apply]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [if_pos h, if_pos (fun j hj => (h j hj).symm)]
  · rw [if_neg h, if_neg (fun h' => h (fun j hj => (h' j hj).symm))]; simp

theorem siteOp_mul_siteOp_ne_apply (i j : ι) (hij : i ≠ j) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ)
    (v : Matrix (Fin (dims j)) (Fin (dims j)) ℂ) (x y : Cfg dims) :
    (siteOp i u * siteOp j v) x y =
      if (∀ k, k ≠ i → k ≠ j → x k = y k) then u (x i) (y i) * v (x j) (y j) else 0 := by
  rw [siteOp_mul_apply]
  simp only [siteOp]
  rw [Finset.sum_eq_single (y i)]
  · by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
    · rw [if_pos h, if_pos]
      · rw [Function.update_of_ne hij.symm]
      · intro k hk
        by_cases hki : k = i
        · subst hki; simp
        · rw [Function.update_of_ne hki]; exact h k hki hk
    · rw [if_neg h, if_neg, mul_zero]
      intro h'; apply h; intro k hki hkj
      have := h' k hkj; rwa [Function.update_of_ne hki] at this
  · intro s _ hs
    rw [if_neg, mul_zero]
    intro h'; apply hs
    have := h' i hij; rwa [Function.update_self] at this
  · intro h; exact absurd (Finset.mem_univ _) h

theorem siteOp_comm (i j : ι) (hij : i ≠ j) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ)
    (v : Matrix (Fin (dims j)) (Fin (dims j)) ℂ) :
    siteOp i u * siteOp j v = siteOp j v * siteOp i u := by
  ext x y
  rw [siteOp_mul_siteOp_ne_apply i j hij, siteOp_mul_siteOp_ne_apply j i hij.symm]
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · rw [if_pos h, if_pos (fun k hkj hki => h k hki hkj), mul_comm]
  · rw [if_neg h, if_neg (fun h' => h (fun k hki hkj => h' k hkj hki))]


theorem siteOp_add (i : ι) (u v : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp (dims := dims) i (u + v) = siteOp i u + siteOp i v := by
  ext x y
  simp only [siteOp, Matrix.add_apply]
  split_ifs <;> simp

theorem ploc_mul_self {m : ℕ} (e : Fin m → ℂ) (he : vnorm e = 1) : Ploc e * Ploc e = Ploc e := by
  have hsum : ∑ k, star (e k) * e k = 1 := by
    have h0 : ∑ k, Complex.normSq (e k) = 1 := by
      have := he; unfold vnorm at this
      rw [Real.sqrt_eq_one] at this; exact this
    have : ∑ k, star (e k) * e k = ((∑ k, Complex.normSq (e k) : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [this, h0]; simp
  ext a b
  simp only [Ploc, ketbra, Matrix.mul_apply]
  calc ∑ k, e a * star (e k) * (e k * star (e b))
      = e a * (∑ k, star (e k) * e k) * star (e b) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ = e a * star (e b) := by rw [hsum]; ring

theorem ploc_conjTranspose {m : ℕ} (e : Fin m → ℂ) : (Ploc e)ᴴ = Ploc e := by
  ext a b; simp [Ploc, ketbra, Matrix.conjTranspose_apply, mul_comm]

theorem Pproj_mul_self (e : RefVecs dims) (he : e.IsUnit) (i : ι) :
    Pproj e i * Pproj e i = Pproj e i := by
  unfold Pproj; rw [siteOp_mul_siteOp, ploc_mul_self _ (he i)]

theorem Pproj_conjTranspose (e : RefVecs dims) (i : ι) : (Pproj e i)ᴴ = Pproj e i := by
  unfold Pproj; rw [siteOp_conjTranspose, ploc_conjTranspose]

theorem Qproj_eq (e : RefVecs dims) (i : ι) : Qproj e i = 1 - Pproj e i := by
  unfold Qproj Pproj Qloc; rw [siteOp_sub, siteOp_one]

theorem Pproj_comm (e : RefVecs dims) (i j : ι) (hij : i ≠ j) :
    Pproj e i * Pproj e j = Pproj e j * Pproj e i := by
  unfold Pproj; exact siteOp_comm i j hij _ _

section vec
variable {κ : Type*} [Fintype κ]

theorem inner_def (u v : κ → ℂ) : CollectivityEntanglement.inner u v = star u ⬝ᵥ v := rfl

theorem inner_mulVec (u v : κ → ℂ) (A : Matrix κ κ ℂ) :
    CollectivityEntanglement.inner u (A *ᵥ v) = CollectivityEntanglement.inner (Aᴴ *ᵥ u) v := by
  rw [inner_def, inner_def, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    Matrix.dotProduct_mulVec]

theorem inner_add (u v w : κ → ℂ) :
    CollectivityEntanglement.inner u (v + w) =
      CollectivityEntanglement.inner u v + CollectivityEntanglement.inner u w := by
  rw [inner_def, inner_def, inner_def, dotProduct_add]

theorem inner_sub (u v w : κ → ℂ) :
    CollectivityEntanglement.inner u (v - w) =
      CollectivityEntanglement.inner u v - CollectivityEntanglement.inner u w := by
  rw [inner_def, inner_def, inner_def, dotProduct_sub]

theorem vnorm_nonneg (u : κ → ℂ) : 0 ≤ vnorm u := Real.sqrt_nonneg _

theorem vnorm_eq_euc (u : κ → ℂ) :
    vnorm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ κ)‖ := by
  rw [EuclideanSpace.norm_eq]; unfold vnorm
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.normSq_eq_norm_sq]

theorem inner_eq_euc (u v : κ → ℂ) :
    CollectivityEntanglement.inner u v =
      @Inner.inner ℂ _ _ (WithLp.toLp 2 u : EuclideanSpace ℂ κ) (WithLp.toLp 2 v) := by
  rw [EuclideanSpace.inner_toLp_toLp]
  unfold CollectivityEntanglement.inner
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem norm_inner_le' (u v : κ → ℂ) :
    ‖CollectivityEntanglement.inner u v‖ ≤ vnorm u * vnorm v := by
  rw [inner_eq_euc, vnorm_eq_euc, vnorm_eq_euc]; exact norm_inner_le_norm _ _

theorem vnorm_sq (v : κ → ℂ) : vnorm v ^ 2 = (CollectivityEntanglement.inner v v).re := by
  unfold vnorm CollectivityEntanglement.inner
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _), Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Complex.normSq_apply, Complex.mul_re]

theorem vnorm_mulVec_le [DecidableEq κ] (A : Matrix κ κ ℂ) (v : κ → ℂ) :
    vnorm (A *ᵥ v) ≤ opNorm A * vnorm v := by
  rw [vnorm_eq_euc, vnorm_eq_euc, opNorm, ← Matrix.toEuclideanCLM_toLp]
  exact ContinuousLinearMap.le_opNorm _ _

theorem expect_add (A B : Matrix κ κ ℂ) (ψ : κ → ℂ) :
    expect (A + B) ψ = expect A ψ + expect B ψ := by
  unfold expect; rw [Matrix.add_mulVec, inner_add]

theorem bound_XTY [DecidableEq κ] (X T Y : Matrix κ κ ℂ) (ψ : κ → ℂ) :
    ‖expect (X * T * Y) ψ‖ ≤ vnorm (Xᴴ *ᵥ ψ) * (opNorm T * vnorm (Y *ᵥ ψ)) := by
  unfold expect
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, inner_mulVec]
  refine (norm_inner_le' _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (vnorm_mulVec_le _ _) (vnorm_nonneg _)

theorem vnorm_proj_sq (P : Matrix κ κ ℂ) (hPh : Pᴴ = P) (hPP : P * P = P) (w : κ → ℂ) :
    vnorm (P *ᵥ w) ^ 2 = (expect P w).re := by
  have : expect P w = CollectivityEntanglement.inner (P *ᵥ w) (P *ᵥ w) := by
    unfold expect
    conv_lhs => rw [← hPP, ← Matrix.mulVec_mulVec, inner_mulVec, hPh]
  rw [vnorm_sq, this]

theorem vnorm_proj_le [DecidableEq κ] (P : Matrix κ κ ℂ) (hPh : Pᴴ = P) (hPP : P * P = P)
    (w : κ → ℂ) : vnorm (P *ᵥ w) ≤ vnorm w := by
  have h1 := vnorm_proj_sq P hPh hPP w
  have hQh : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hPP, sub_self, sub_zero]
  have h2 := vnorm_proj_sq (1 - P) hQh hQQ w
  have h3 : vnorm w ^ 2 = (expect P w).re + (expect (1 - P) w).re := by
    rw [vnorm_sq]
    unfold expect
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, inner_sub]
    simp
  have ha := vnorm_nonneg (P *ᵥ w)
  have hb := vnorm_nonneg w
  have hc := sq_nonneg (vnorm ((1 - P) *ᵥ w))
  nlinarith

end vec

end L1Aux

open L1Aux in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ} (e : RefVecs dims)
    (he : e.IsUnit) (i j : ι) (hij : i ≠ j) (T : Op dims) (hT : T.IsHermitian)
    (hsupp : IsSupportedOn T {i, j}) (hPi : Pproj e i * T * Pproj e i = 0)
    (hPj : Pproj e j * T * Pproj e j = 0) (ψ : Vec dims) (hψ : vnorm ψ = 1) :
    ‖expect T ψ‖ ≤ 2 * opNorm T * (Real.sqrt (expect (Qproj e i * Qproj e j) ψ).re +
      Real.sqrt ((expect (Qproj e i) ψ).re * (expect (Qproj e j) ψ).re)) := by
  have hQ1 : Qproj e i = 1 - Pproj e i := Qproj_eq e i
  have hQ2 : Qproj e j = 1 - Pproj e j := Qproj_eq e j
  have hP1P1 : Pproj e i * Pproj e i = Pproj e i := Pproj_mul_self e he i
  have hP2P2 : Pproj e j * Pproj e j = Pproj e j := Pproj_mul_self e he j
  have hP1h : (Pproj e i)ᴴ = Pproj e i := Pproj_conjTranspose e i
  have hP2h : (Pproj e j)ᴴ = Pproj e j := Pproj_conjTranspose e j
  have hc : Pproj e i * Pproj e j = Pproj e j * Pproj e i := Pproj_comm e i j hij
  set P1 := Pproj e i with hP1def
  set P2 := Pproj e j with hP2def
  set Q1 := Qproj e i with hQ1def
  set Q2 := Qproj e j with hQ2def
  have hQ1h : Q1ᴴ = Q1 := by rw [hQ1, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP1h]
  have hQ2h : Q2ᴴ = Q2 := by rw [hQ2, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP2h]
  have hQ1Q1 : Q1 * Q1 = Q1 := by
    rw [hQ1]; simp only [sub_mul, mul_sub, one_mul, mul_one, hP1P1, sub_self, sub_zero]
  have hQ2Q2 : Q2 * Q2 = Q2 := by
    rw [hQ2]; simp only [sub_mul, mul_sub, one_mul, mul_one, hP2P2, sub_self, sub_zero]
  have hQ1P2 : Q1 * P2 = P2 * Q1 := by
    rw [hQ1]; simp only [sub_mul, mul_sub, one_mul, mul_one, hc]
  have hP1Q2 : P1 * Q2 = Q2 * P1 := by
    rw [hQ2]; simp only [sub_mul, mul_sub, one_mul, mul_one, hc]
  have hQ1Q2 : Q1 * Q2 = Q2 * Q1 := by
    rw [hQ1, hQ2]; simp only [sub_mul, mul_sub, one_mul, mul_one, hc]; abel
  have hRh : (Q1 * Q2)ᴴ = Q1 * Q2 := by
    rw [Matrix.conjTranspose_mul, hQ1h, hQ2h, hQ1Q2]
  have hRR : Q1 * Q2 * (Q1 * Q2) = Q1 * Q2 := by
    calc Q1 * Q2 * (Q1 * Q2) = Q1 * (Q2 * Q1) * Q2 := by noncomm_ring
      _ = Q1 * (Q1 * Q2) * Q2 := by rw [hQ1Q2]
      _ = (Q1 * Q1) * (Q2 * Q2) := by noncomm_ring
      _ = Q1 * Q2 := by rw [hQ1Q1, hQ2Q2]
  -- the operator identity
  have hsplit : P1 * Q2 + P1 * P2 = P1 := by rw [hQ2]; noncomm_ring
  have f2 : (Q1 * P2) * T * (Q1 * P2) = 0 := by
    calc (Q1 * P2) * T * (Q1 * P2) = (Q1 * P2) * T * (P2 * Q1) := by rw [hQ1P2]
      _ = Q1 * (P2 * T * P2) * Q1 := by noncomm_ring
      _ = 0 := by rw [hPj]; noncomm_ring
  have f3 : P1 * T * (Q1 * P2) = (P1 * Q2) * T * (Q1 * P2) := by
    have z : (P1 * P2) * T * (Q1 * P2) = 0 := by
      calc (P1 * P2) * T * (Q1 * P2) = (P1 * P2) * T * (P2 * Q1) := by rw [hQ1P2]
        _ = P1 * (P2 * T * P2) * Q1 := by noncomm_ring
        _ = 0 := by rw [hPj]; noncomm_ring
    calc P1 * T * (Q1 * P2) = (P1 * Q2 + P1 * P2) * T * (Q1 * P2) := by rw [hsplit]
      _ = (P1 * Q2) * T * (Q1 * P2) + (P1 * P2) * T * (Q1 * P2) := by noncomm_ring
      _ = (P1 * Q2) * T * (Q1 * P2) := by rw [z, add_zero]
  have f4 : (Q1 * P2) * T * P1 = (Q1 * P2) * T * (P1 * Q2) := by
    have z : (Q1 * P2) * T * (P1 * P2) = 0 := by
      calc (Q1 * P2) * T * (P1 * P2) = (Q1 * P2) * T * (P2 * P1) := by rw [hc]
        _ = Q1 * (P2 * T * P2) * P1 := by noncomm_ring
        _ = 0 := by rw [hPj]; noncomm_ring
    calc (Q1 * P2) * T * P1 = (Q1 * P2) * T * (P1 * Q2 + P1 * P2) := by rw [hsplit]
      _ = (Q1 * P2) * T * (P1 * Q2) + (Q1 * P2) * T * (P1 * P2) := by noncomm_ring
      _ = (Q1 * P2) * T * (P1 * Q2) := by rw [z, add_zero]
  have h1R : 1 - Q1 * Q2 = P1 + Q1 * P2 := by rw [hQ1, hQ2]; noncomm_ring
  have hT2 : (1 - Q1 * Q2) * T * (1 - Q1 * Q2) =
      (P1 * Q2) * T * (Q1 * P2) + (Q1 * P2) * T * (P1 * Q2) := by
    rw [h1R]
    have : (P1 + Q1 * P2) * T * (P1 + Q1 * P2) = P1 * T * P1 + P1 * T * (Q1 * P2) +
        (Q1 * P2) * T * P1 + (Q1 * P2) * T * (Q1 * P2) := by noncomm_ring
    rw [this, hPi, f2, f3, f4]; abel
  have hdec : T = (Q1 * Q2) * T * 1 + (1 - Q1 * Q2) * T * (Q1 * Q2) +
      (P1 * Q2) * T * (Q1 * P2) + (Q1 * P2) * T * (P1 * Q2) := by
    have hT1 : T = (Q1 * Q2) * T * 1 + (1 - Q1 * Q2) * T * (Q1 * Q2) +
        (1 - Q1 * Q2) * T * (1 - Q1 * Q2) := by noncomm_ring
    rw [hT2, ← add_assoc] at hT1
    exact hT1
  have hexp : expect T ψ = expect ((Q1 * Q2) * T * 1) ψ + expect ((1 - Q1 * Q2) * T * (Q1 * Q2)) ψ +
      expect ((P1 * Q2) * T * (Q1 * P2)) ψ + expect ((Q1 * P2) * T * (P1 * Q2)) ψ := by
    conv_lhs => rw [hdec]
    simp only [expect_add]
  -- norms
  set N := opNorm T with hNdef
  have hN : 0 ≤ N := norm_nonneg _
  set sij := vnorm ((Q1 * Q2) *ᵥ ψ) with hsijdef
  set si := vnorm (Q1 *ᵥ ψ) with hsidef
  set sj := vnorm (Q2 *ᵥ ψ) with hsjdef
  have b1 : ‖expect ((Q1 * Q2) * T * 1) ψ‖ ≤ sij * (N * 1) := by
    have := bound_XTY (Q1 * Q2) T 1 ψ
    rwa [hRh, Matrix.one_mulVec, hψ] at this
  have b2 : ‖expect ((1 - Q1 * Q2) * T * (Q1 * Q2)) ψ‖ ≤ 1 * (N * sij) := by
    refine (bound_XTY _ T _ ψ).trans ?_
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hN (vnorm_nonneg _))
    have h1h : (1 - Q1 * Q2)ᴴ = 1 - Q1 * Q2 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hRh]
    have h11 : (1 - Q1 * Q2) * (1 - Q1 * Q2) = 1 - Q1 * Q2 := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hRR, sub_self, sub_zero]
    rw [h1h, ← hψ]
    exact vnorm_proj_le _ h1h h11 ψ
  have b3 : ‖expect ((P1 * Q2) * T * (Q1 * P2)) ψ‖ ≤ sj * (N * si) := by
    refine (bound_XTY _ T _ ψ).trans ?_
    have e1 : (P1 * Q2)ᴴ *ᵥ ψ = P1 *ᵥ (Q2 *ᵥ ψ) := by
      rw [Matrix.conjTranspose_mul, hQ2h, hP1h, ← hP1Q2, Matrix.mulVec_mulVec]
    have e2 : (Q1 * P2) *ᵥ ψ = P2 *ᵥ (Q1 *ᵥ ψ) := by
      rw [hQ1P2, Matrix.mulVec_mulVec]
    rw [e1, e2]
    exact mul_le_mul (vnorm_proj_le P1 hP1h hP1P1 _)
      (mul_le_mul_of_nonneg_left (vnorm_proj_le P2 hP2h hP2P2 _) hN)
      (mul_nonneg hN (vnorm_nonneg _)) (vnorm_nonneg _)
  have b4 : ‖expect ((Q1 * P2) * T * (P1 * Q2)) ψ‖ ≤ si * (N * sj) := by
    refine (bound_XTY _ T _ ψ).trans ?_
    have e1 : (Q1 * P2)ᴴ *ᵥ ψ = P2 *ᵥ (Q1 *ᵥ ψ) := by
      rw [Matrix.conjTranspose_mul, hP2h, hQ1h, Matrix.mulVec_mulVec]
    have e2 : (P1 * Q2) *ᵥ ψ = P1 *ᵥ (Q2 *ᵥ ψ) := by
      rw [Matrix.mulVec_mulVec]
    rw [e1, e2]
    exact mul_le_mul (vnorm_proj_le P2 hP2h hP2P2 _)
      (mul_le_mul_of_nonneg_left (vnorm_proj_le P1 hP1h hP1P1 _) hN)
      (mul_nonneg hN (vnorm_nonneg _)) (vnorm_nonneg _)
  have hsij : Real.sqrt (expect (Q1 * Q2) ψ).re = sij := by
    rw [← vnorm_proj_sq (Q1 * Q2) hRh hRR ψ, Real.sqrt_sq (vnorm_nonneg _)]
  have hsi : (expect Q1 ψ).re = si ^ 2 := (vnorm_proj_sq Q1 hQ1h hQ1Q1 ψ).symm
  have hsj : (expect Q2 ψ).re = sj ^ 2 := (vnorm_proj_sq Q2 hQ2h hQ2Q2 ψ).symm
  rw [hsij, hsi, hsj, ← mul_pow, Real.sqrt_sq (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _)), hexp]
  calc _ ≤ ‖expect ((Q1 * Q2) * T * 1) ψ‖ + ‖expect ((1 - Q1 * Q2) * T * (Q1 * Q2)) ψ‖ +
        ‖expect ((P1 * Q2) * T * (Q1 * P2)) ψ‖ + ‖expect ((Q1 * P2) * T * (P1 * Q2)) ψ‖ :=
        norm_add₄_le
    _ ≤ sij * (N * 1) + 1 * (N * sij) + sj * (N * si) + si * (N * sj) := by
        gcongr
    _ = 2 * N * (sij + si * sj) := by ring
