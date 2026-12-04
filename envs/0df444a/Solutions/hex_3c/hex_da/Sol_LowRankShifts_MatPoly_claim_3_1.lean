-- Prove2me | solution 1 for LowRankShifts.MatPoly.claim_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:10:43.167801+00:00
-- url     : https://prove2.me/submissions/475144b2-f236-4eca-88be-12a1d35bc546

import Mathlib
import Definitions.hex_74.hex_b7.Def_LowRankShifts_MatPoly_Fourier


open Matrix

namespace LowRankClaim31Aux

open LowRankShifts.MatPoly

variable {p : ℕ} [Fact p.Prime]

lemma omegaInvPow_eq (z : ZMod p) :
    omegaInvPow z = ZMod.stdAddChar (N := p) (-z) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ZMod.toCircle_apply, omegaInvPow,
    Complex.exp_neg]

lemma addChar_sum {ι : Type*} (ψ : AddChar (ZMod p) ℂ) (s : Finset ι) (f : ι → ZMod p) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma charSum {m r : ℕ} (M : Matrix (Fin m) (Fin r) (ZMod p)) :
    ∑ V : Matrix (Fin m) (Fin r) (ZMod p),
        ZMod.stdAddChar (N := p) (-(∑ j, ∑ k, M j k * V j k)) =
      if M = 0 then ((p : ℂ) ^ (m * r)) else 0 := by
  have hψ := ZMod.isPrimitive_stdAddChar p
  have key : ∀ j k, ∑ x : ZMod p, ZMod.stdAddChar (N := p) (-(M j k * x)) =
      if M j k = 0 then (p : ℂ) else 0 := by
    intro j k
    have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p)) (-(M j k)) hψ
    simp only [neg_eq_zero, ZMod.card] at this
    convert this using 2 with x
    · ring_nf
    · split_ifs <;> simp
  have h1 : ∀ V : Matrix (Fin m) (Fin r) (ZMod p),
      ZMod.stdAddChar (N := p) (-(∑ j, ∑ k, M j k * V j k)) =
        ∏ j, ∏ k, ZMod.stdAddChar (N := p) (-(M j k * V j k)) := by
    intro V
    simp only [← Finset.sum_neg_distrib, addChar_sum]
  simp_rw [h1]
  have h2 : ∑ V : Matrix (Fin m) (Fin r) (ZMod p),
      ∏ j, ∏ k, ZMod.stdAddChar (N := p) (-(M j k * V j k)) =
      ∏ j, ∏ k, ∑ x : ZMod p, ZMod.stdAddChar (N := p) (-(M j k * x)) := by
    simp_rw [Fintype.prod_sum]
    rfl
  rw [h2]
  simp_rw [key, Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  by_cases hM : M = 0
  · simp [hM, ← pow_mul, mul_comm]
  · have : ¬ ∀ i j, M i j = 0 := fun h => hM (Matrix.ext h)
    simp [hM, this]

lemma card_ker {n m r : ℕ} (W : Matrix (Fin n) (Fin m) (ZMod p)) :
    Fintype.card {U : Matrix (Fin n) (Fin r) (ZMod p) // Wᵀ * U = 0} = p ^ ((n - W.rank) * r) := by
  classical
  let K := LinearMap.ker (Wᵀ.mulVecLin)
  let e : {U : Matrix (Fin n) (Fin r) (ZMod p) // Wᵀ * U = 0} ≃ (Fin r → K) :=
    { toFun := fun U k => ⟨fun i => U.1 i k, by
        simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext j
        have := congrFun (congrFun U.2 j) k
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
      invFun := fun φ => ⟨Matrix.of fun i k => (φ k).1 i, by
        ext j k
        have := congrFun (LinearMap.mem_ker.1 (φ k).2) j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.zero_apply] at this
        simpa [Matrix.mul_apply] using this⟩
      left_inv := fun U => by ext; rfl
      right_inv := fun φ => by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Module.card_eq_pow_finrank (K := ZMod p),
    ZMod.card, ← pow_mul]
  congr 2
  show Module.finrank (ZMod p) (LinearMap.ker Wᵀ.mulVecLin) = _
  have h := LinearMap.finrank_range_add_finrank_ker (Wᵀ.mulVecLin)
  have hr : Module.finrank (ZMod p) (LinearMap.range Wᵀ.mulVecLin) = W.rank := by
    rw [← Matrix.rank_transpose W]; rfl
  simp only [Module.finrank_fin_fun] at h
  omega

lemma frob_mul {n m r : ℕ} (W : Matrix (Fin n) (Fin m) (ZMod p))
    (U : Matrix (Fin n) (Fin r) (ZMod p)) (V : Matrix (Fin m) (Fin r) (ZMod p)) :
    frob W (U * Vᵀ) = ∑ j, ∑ k, (Wᵀ * U) j k * V j k := by
  simp only [frob, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma fourier_eq {n m r : ℕ} (W : Matrix (Fin n) (Fin m) (ZMod p)) :
    LowRankShifts.MatPoly.fourier (fun L => (lowRankLaw n m r L : ℂ)) W =
      (∑ UV : Matrix (Fin n) (Fin r) (ZMod p) × Matrix (Fin m) (Fin r) (ZMod p),
        omegaInvPow (frob W (UV.1 * UV.2ᵀ))) /
      (Fintype.card (Matrix (Fin n) (Fin r) (ZMod p) × Matrix (Fin m) (Fin r) (ZMod p)) : ℂ) := by
  classical
  simp only [LowRankShifts.MatPoly.fourier, lowRankLaw, ZamirInversion581.Mult.unifProb]
  push_cast
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ (fun UV : Matrix (Fin n) (Fin r) (ZMod p) ×
    Matrix (Fin m) (Fin r) (ZMod p) => UV.1 * UV.2ᵀ) (fun UV => omegaInvPow (frob W (UV.1 * UV.2ᵀ)))]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 3
  ext
  simp

theorem main {n m r : ℕ} (W : Matrix (Fin n) (Fin m) (ZMod p)) :
    LowRankShifts.MatPoly.fourier (fun L => (lowRankLaw n m r L : ℂ)) W = ((p : ℂ) ^ (r * W.rank))⁻¹ := by
  classical
  rw [fourier_eq, Fintype.sum_prod_type]
  simp_rw [frob_mul, omegaInvPow_eq, charSum]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype, card_ker]
  have hc : Fintype.card (Matrix (Fin n) (Fin r) (ZMod p) × Matrix (Fin m) (Fin r) (ZMod p)) =
      p ^ ((n - W.rank) * r) * p ^ (r * W.rank) * p ^ (m * r) := by
    have hk := Matrix.rank_le_height W
    have : n * r = (n - W.rank) * r + r * W.rank := by
      rw [mul_comm r, ← add_mul, Nat.sub_add_cancel hk]
    have h2 : ∀ a : ℕ, Fintype.card (Matrix (Fin a) (Fin r) (ZMod p)) = p ^ (a * r) := by
      intro a
      rw [Fintype.card_congr (Matrix.of (m := Fin a) (n := Fin r) (α := ZMod p)).symm]
      simp [ZMod.card, ← pow_mul, mul_comm]
    rw [Fintype.card_prod, h2, h2, this, pow_add]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [hc]
  push_cast
  field_simp

end LowRankClaim31Aux

theorem solution {p : ℕ} [Fact p.Prime] (n m r : ℕ) :
    (∀ W : Matrix (Fin n) (Fin m) (ZMod p),
      LowRankShifts.MatPoly.fourier
        (fun L => (LowRankShifts.MatPoly.lowRankLaw n m r L : ℂ)) W =
        ((p : ℂ) ^ (r * W.rank))⁻¹) ∧
    (∀ W : Matrix (Fin n) (Fin m) (ZMod p), W ≠ 0 →
      ‖LowRankShifts.MatPoly.fourier
        (fun L => (LowRankShifts.MatPoly.lowRankLaw n m r L : ℂ)) W‖ ≤ ((p : ℝ) ^ r)⁻¹) := by
  refine ⟨fun W => LowRankClaim31Aux.main W, fun W hW => ?_⟩
  rw [LowRankClaim31Aux.main W]
  have hrk : 1 ≤ W.rank := by
    by_contra h
    have h0 : W.rank = 0 := by omega
    have hbot : LinearMap.range W.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h0
    apply hW
    ext i j
    have h1 : W.mulVecLin (Pi.single j 1) = 0 := by
      rw [LinearMap.range_eq_bot.1 hbot]; rfl
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using congrFun h1 i
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [norm_inv, norm_pow, Complex.norm_natCast]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ hp (Nat.le_mul_of_pos_right r hrk)
