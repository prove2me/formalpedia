-- Prove2me | solution 1 for MayersUSQC.lemma_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:01:41.170178+00:00
-- url     : https://prove2.me/submissions/f9e806ea-71bb-4e96-9df5-d149cd26e318
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Theorems.hex_c9.hex_ca.Thm_MayersUSQC_mod_bad_code_mass
import Theorems.hex_47.hex_e0.Thm_MayersUSQC_sphere_key_l1
import Theorems.hex_1f.hex_b5.Thm_MayersUSQC_pf_view_sum_le_one

open MayersUSQC Classical
open scoped ComplexOrder

private lemma tailBound (m : ℕ) (p : Bits m → ℝ) (S c e : ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = S) (hS : 0 < S) (he : 0 < e)
    (hl : ∑ k, |p k - c| ≤ e * S) :
    let r := Real.sqrt (2 * e)
    (∑ k, if ¬ |p k / S - ((2:ℝ)^m)⁻¹| ≤ ((2:ℝ)^m)⁻¹ * (e+r)
      then p k else 0) ≤ (e+2*r)*S := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  by_cases big : 1 ≤ e
  · refine le_trans (b := ∑ k, p k) (Finset.sum_le_sum fun k _ => ?_) ?_
    · split <;> simp [hp]
    rw [hs]
    exact le_mul_of_one_le_left hS.le (by linarith)
  let n := (2:ℝ)^m
  have hn : 0 < n := by unfold n; positivity
  let w := n⁻¹ * S
  have hc : |w - c| ≤ e*w := by
    have h := (Finset.abs_sum_le_sum_abs (fun k => p k - c) Finset.univ).trans hl
    rw [Finset.sum_sub_distrib, hs, Finset.sum_const, nsmul_eq_mul] at h
    have card : (Finset.univ : Finset (Bits m)).card = 2^m := by
      simp [Bits, ZMod.card]
    rw [card, Nat.cast_pow, Nat.cast_ofNat] at h
    apply le_of_mul_le_mul_left _ hn
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub, show n*w=S by
      unfold w; field_simp, mul_left_comm n e, show n*w=S by unfold w; field_simp]
    exact h
  apply le_of_mul_le_mul_left _ hr
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ k, (r+1+e)*|p k-c|) (Finset.sum_le_sum fun k _ => ?_) ?_
  · split
    next h =>
      have hb : w * (e+r) < |p k - w| := by
        have t := mul_lt_mul_of_pos_right (lt_of_not_ge h) hS
        rw [← abs_of_pos hS, ← abs_mul, abs_of_pos hS, sub_mul, div_mul_cancel₀ _ hS.ne'] at t
        unfold w n
        linarith
      have hd := abs_sub_le (p k) c w
      rw [abs_sub_comm c w] at hd
      have ha := le_abs_self (p k-c)
      have hb' := le_abs_self (c-w)
      rw [abs_sub_comm c w] at hb'
      have h1 : r*w ≤ |p k-c| := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 he.le,
        mul_le_mul_of_nonneg_left (show p k ≤ |p k-c| + w + e*w by linarith) hr.le]
    next => rw [mul_zero]; positivity
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ r+1+e)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hS.le
  have sq : r^2 = 2*e := Real.sq_sqrt (by positivity)
  nlinarith
private lemma finitePre (N : ℕ) : Finite (ModPre N) := by
  apply Finite.of_injective (fun q : ModPre N => (q.bt, q.a, q.R, q.h, q.gEbar))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
  simp

private lemma eventSum {V : Type} [Fintype V] {m : V → ℕ}
    (p : KeyView V m → ℝ) (E : V → Prop) [DecidablePred E] :
    probEvent p (fun x => E x.1) = ∑ v, if E v then probView p v else 0 := by
  classical
  unfold probEvent
  rw [tsum_fintype, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : E v <;> simp [h, probView]

theorem solution (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (hε : 0 < P.ε) (hτ : 0 < P.τ) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (γ : ℝ) (hγ : 0 < γ) :
    let lam := (2 : ℝ) ^ (-(P.τ * P.nEmin))
    let η := 2 * Real.sqrt γ + γ
    let σ := η + Real.sqrt (2 * η)
    probEvent (modLaw P rule A) (fun x =>
        SmallSphere P rule A γ (dPlus P P.ε x.1.1.1.toPub) x.1 ∧ X2' P rule x.1.1.1.toPub ∧
          X3 P rule x.1.1.1.toPub ∧ ¬ IsInformative (modLaw P rule A) σ x) ≤
      lam + η + 2 * Real.sqrt (2 * η) := by
  intro lam e σ
  let : Fintype (ModPre N) := @Fintype.ofFinite _ (finitePre N)
  let p := modLaw P rule A
  let r := Real.sqrt (2*e)
  have he : 0 < e := by unfold e; positivity
  have hr : 0 < r := by unfold r; positivity
  have hp (x) : 0 ≤ p x := by
    unfold p modLaw
    repeat' (apply Finset.sum_nonneg; intro _ _)
    dsimp only
    split
    · apply mul_nonneg
      · unfold tapePrior
        have : 0 ≤ 1 - P.pT := sub_nonneg.mpr hpT1
        positivity
      · exact ((A.M_psd _ _).dotProduct_mulVec_nonneg _).1
    · exact le_rfl
  let good := fun v : ModView N rule J =>
    SmallSphere P rule A γ (dPlus P P.ε v.1.1.toPub) v ∧
    X2' P rule v.1.1.toPub ∧ X3 P rule v.1.1.toPub
  let bad := fun v : ModView N rule J =>
    X2' P rule v.1.1.toPub ∧ X3 P rule v.1.1.toPub ∧
    ¬ dWGe (rule.F v.1.1.toPub) v.1.2.2 (2 * (dPlus P P.ε v.1.1.toPub : ℝ))
  have hb : probEvent p (fun x => bad x.1) ≤ lam :=
    mod_bad_code_mass N P hδ hpT hpT1 hε hτ rule A
  rw [eventSum p bad] at hb
  have ht := pf_view_sum_le_one N P hδ hpT hpT1 hε rule A Finset.univ
  change (∑ v, probView p v) ≤ 1 at ht
  have regroup (a b c d : Prop) : (a ∧ b ∧ c ∧ d) = ((a ∧ b ∧ c) ∧ d) := propext (by tauto)
  simp only [regroup]
  change probEvent p (fun x => good x.1 ∧ ¬ IsInformative p σ x) ≤ lam + e + 2*r
  unfold probEvent
  rw [tsum_fintype, Fintype.sum_sigma]
  refine le_trans (b := ∑ v, ((if bad v then probView p v else 0) +
    (e+2*r)*probView p v)) (Finset.sum_le_sum fun v _ => ?_) ?_
  · have hv : 0 ≤ probView p v := Finset.sum_nonneg fun k _ => hp ⟨v,k⟩
    have hu : (∑ k : Bits (modLen rule v), @ite ℝ (good v ∧ ¬ IsInformative p σ ⟨v,k⟩) (Classical.propDecidable _)
        (p ⟨v,k⟩) 0) ≤ probView p v := by
      apply Finset.sum_le_sum
      intro k _
      split
      · exact le_rfl
      · exact hp _
    by_cases b : bad v
    · rw [if_pos b]
      apply hu.trans; apply le_add_of_nonneg_right; positivity
    rw [if_neg b, zero_add]
    by_cases g : good v
    · rcases hv.eq_or_lt with hz|hpos
      · apply hu.trans; rw [← hz, mul_zero]
      have hd : dWGe (rule.F v.1.1.toPub) v.1.2.2 (2 * (dPlus P P.ε v.1.1.toPub : ℝ)) :=
        Classical.byContradiction fun h => b ⟨g.2.1,g.2.2,h⟩
      obtain ⟨c,hc⟩ := sphere_key_l1 N P hδ hpT hpT1 hε rule A γ hγ v hpos g.1 hd
      simp only [g, true_and, IsInformative, condKey]
      exact tailBound (modLen rule v) (fun k => p ⟨v,k⟩) _ c e (fun _ => hp _) rfl hpos he hc
    · simp only [g, false_and, if_false, Finset.sum_const_zero]
      positivity
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc lam]
  exact add_le_add hb (mul_le_of_le_one_right (by positivity) ht)
