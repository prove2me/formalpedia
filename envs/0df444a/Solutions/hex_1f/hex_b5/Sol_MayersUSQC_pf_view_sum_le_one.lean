-- Prove2me | solution 1 for MayersUSQC.pf_view_sum_le_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T15:09:21.548697+00:00
-- url     : https://prove2.me/submissions/2b15ca85-96c1-4959-889e-fd2cc2f68a52

import Mathlib

import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

namespace MayersUSQC

set_option maxHeartbeats 2000000

-- Progress: worker#2 restarted after worker#1 died.
-- Route: views are disjoint events under modLaw; subset sum <= full sum = 1.
-- If no ready sum_probView = 1 lemma exists, bound the subset sum directly
-- via the counting identity. Open Classical Matrix below.
open Classical Matrix in
theorem _root_.solution (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (S : Finset (ModView N rule J)) :
    ∑ v ∈ S, probView (modLaw P rule A) v ≤ 1 := by
  open ComplexOrder in
  have hpsd : ∀ (M : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ), M.PosSemidef → ∀ ψ : (Fin N → ZMod 2) → ℂ, 0 ≤ (star ψ ⬝ᵥ (M *ᵥ ψ)).re := by
    intro M h ψ
    exact (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg ψ)).1
  have hi : ∀ (p : Prop) [Decidable p] (w : ℝ), 0 ≤ w → (if p then w else 0) ≤ w := by
    intro p _ w hw; split_ifs <;> simp [hw]
  have htp : ∀ R : Finset (Fin N), 0 ≤ tapePrior P.pT R := by
    intro R; unfold tapePrior
    have := sub_nonneg.2 hpT1
    positivity
  unfold probView
  rw [← Finset.sum_sigma S (fun v => (Finset.univ : Finset (Fin (modLen rule v) → ZMod 2))) (fun x => modLaw P rule A x)]
  set T := S.sigma (fun v => (Finset.univ : Finset (Fin (modLen rule v) → ZMod 2)))
  unfold modLaw
  simp only [Finset.sum_comm (s := T)]
  simp only [Finset.sum_ite_eq]
  refine le_trans (Finset.sum_le_sum fun bt _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun R _ =>
    Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun K _ =>
    Finset.sum_le_sum fun j _ => hi _ _ ?_) ?_
  · exact mul_nonneg (mul_nonneg (htp R) (by positivity)) (hpsd _ (A.M_psd _ _) _)
  · have hS : ∀ (c : ModInput N rule) (ψ : (Fin N → ZMod 2) → ℂ), ∑ j, (star ψ ⬝ᵥ (A.M c j *ᵥ ψ)).re = (star ψ ⬝ᵥ (A.Mh c.1.bt c.1.h *ᵥ ψ)).re := by
      intro c ψ
      rw [← A.marginal c, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    have hT : ∀ bt (ψ : (Fin N → ZMod 2) → ℂ), ∑ h, (star ψ ⬝ᵥ (A.Mh bt h *ᵥ ψ)).re = (star ψ ⬝ᵥ ψ).re := by
      intro bt ψ
      rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, (A.Mh_povm bt).2, Matrix.one_mulVec]
    have hK : ∀ (t c : ℝ) (m : ℕ) (X : Finset (Fin N)), t * ((2:ℝ)^(m * X.card))⁻¹ * ∑ K : Matrix (Fin m) X (ZMod 2), c = t * c := by
      intro t c m X
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : (Fintype.card (Matrix (Fin m) X (ZMod 2)) : ℝ) = 2^(m * X.card) := by
        change ((Fintype.card (Fin m → X → ZMod 2) : ℕ) : ℝ) = _
        simp [Fintype.card_fun, ZMod.card, ← pow_mul, mul_comm]
      rw [this]; field_simp
    have hb : ∀ (bt a : Fin N → Bool) (R : Finset (Fin N)) (g : Fin N → ZMod 2) (h : Outcome N), (modPre bt a R g h).bt = bt ∧ (modPre bt a R g h).h = h := fun _ _ _ _ _ => ⟨rfl, rfl⟩
    simp only [← Finset.mul_sum, hS, hb, PubPre.nE, hK, hT]
    have hq : ∀ (x : ZMod 2) (θ : Bool), ∑ y : ZMod 2, star (qubitState x θ y) * qubitState x θ y = 1 := by
      intro x θ
      have h2 : ((Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have h3 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1/2 := by rw [← mul_inv, h2]; norm_num
      have hs : ∀ f : ZMod 2 → ℂ, ∑ y, f y = f 0 + f 1 := fun f => Fin.sum_univ_two f
      have hx : x = 0 ∨ x = 1 := by revert x; decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [hs]
      rcases hx with rfl | rfl <;> cases θ <;> simp [qubitState, h10, div_mul_div_comm, h2, h3] <;> norm_num
    have hN : ∀ (g : Fin N → ZMod 2) (a : Fin N → Bool), (star (bb84 g a) ⬝ᵥ bb84 g a).re = 1 := by
      intro g a
      have : star (bb84 g a) ⬝ᵥ bb84 g a = ∏ i, ∑ y : ZMod 2, star (qubitState (g i) (a i) y) * qubitState (g i) (a i) y := by
        rw [Fintype.prod_sum]
        simp only [dotProduct, bb84, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
      rw [this, Finset.prod_congr rfl (fun i _ => hq _ _)]; simp
    have hB : ∑ R : Finset (Fin N), P.pT^R.card * (1-P.pT)^(N-R.card) = 1 := by
      have := Finset.sum_pow_mul_eq_add_pow P.pT (1-P.pT) (Finset.univ : Finset (Fin N))
      simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
      rw [this]; simp
    simp only [hN, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold tapePrior
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show ∑ i : Finset (Fin N), P.pT ^ i.card * ((1 - P.pT) ^ (N - i.card) * (Fintype.card (Fin N → ZMod 2) : ℝ)) = (∑ R : Finset (Fin N), P.pT^R.card * (1-P.pT)^(N-R.card)) * (Fintype.card (Fin N → ZMod 2) : ℝ) by
      rw [Finset.sum_mul]; simp only [mul_assoc], hB]
    simp [Fintype.card_fun, ZMod.card]
