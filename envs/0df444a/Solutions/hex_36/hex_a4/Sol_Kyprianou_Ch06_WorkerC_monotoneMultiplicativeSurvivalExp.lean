-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.monotoneMultiplicativeSurvivalExp
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:16:48.701073+00:00
-- url     : https://prove2.me/submissions/6c2f4716-5645-4d45-bb6b-229b0eced87a

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (p : NNReal → ENNReal)
    (hBound : ∀ t, p t ≤ 1) (hAnti : Antitone p)
    (hMul : ∀ s t, p (s+t) = p s * p t)
    (hPos : ∃ t : NNReal, 0 < t ∧ 0 < p t) :
    ∃ q : Real, 0 ≤ q ∧ (∀ t : NNReal, p t =
      ENNReal.ofReal (Real.exp (-q*(t : Real)))) ∧
      ((∃ t, p t < 1) ↔ 0 < q) := by
  have hFin (t : NNReal) : p t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hBound t)
  let f : NNReal → Real := fun t => (p t).toReal
  have hFBound (t : NNReal) : f t ≤ 1 := by
    exact (ENNReal.toReal_le_toReal (hFin t) ENNReal.one_ne_top).mpr (hBound t)
  have hFAnti : Antitone f := fun a b hab =>
    (ENNReal.toReal_le_toReal (hFin b) (hFin a)).mpr (hAnti hab)
  have hFMul (s t : NNReal) : f (s+t) = f s*f t := by
    simp [f,hMul,ENNReal.toReal_mul]
  obtain ⟨δ,hδ,hpδ⟩ := hPos
  have hpδ' : 0 < f δ := ENNReal.toReal_pos (ne_of_gt hpδ) (hFin δ)
  have hZero : f 0 = 1 := by
    have h := hFMul 0 δ
    rw [zero_add] at h
    exact (mul_right_cancel₀ (ne_of_gt hpδ') (by simpa using h.symm))
  have hPow (n : Nat) (t : NNReal) : f ((n : NNReal)*t) = f t ^ n := by
    induction n with
    | zero => simp [hZero]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hFMul,ih,pow_succ]
  have hfPos (t : NNReal) : 0 < f t := by
    obtain ⟨n,hn⟩ := exists_nat_ge (t/δ)
    have ht : t ≤ (n : NNReal)*δ := (div_le_iff₀ hδ).mp hn
    have h := hFAnti ht
    rw [hPow] at h
    exact (pow_pos hpδ' _).trans_le h
  let g : NNReal → Real := fun t => -Real.log (f t)
  have hg0 : g 0 = 0 := by simp [g,hZero]
  have hgAdd (s t : NNReal) : g (s+t) = g s + g t := by
    dsimp [g]
    rw [hFMul,Real.log_mul (ne_of_gt (hfPos s)) (ne_of_gt (hfPos t))]
    ring
  have hgMono : Monotone g := fun a b hab =>
    neg_le_neg (Real.log_le_log (hfPos b) (hFAnti hab))
  have hq : 0 ≤ g 1 := hg0 ▸ hgMono (show (0 : NNReal) ≤ 1 from zero_le)
  have hgNat (n : Nat) (t : NNReal) : g ((n : NNReal)*t) = (n : Real)*g t := by
    induction n with
    | zero => simp [hg0]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hgAdd,ih,Nat.cast_succ,add_mul,one_mul]
  have hgLin (t : NNReal) : g t = (t : Real)*g 1 := by
    by_contra hne
    have hdiff : 0 < |g t - (t : Real)*g 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n,hn⟩ := exists_nat_gt (g 1 / |g t - (t : Real)*g 1|)
    have hbig : g 1 < (n : Real)*|g t - (t : Real)*g 1| := (div_lt_iff₀ hdiff).mp hn
    let k : Nat := ⌊(n : Real)*(t : Real)⌋₊
    have hk : (k : Real) ≤ (n : Real)*(t : Real) := Nat.floor_le (by positivity)
    have hk' : (n : Real)*(t : Real) < (k : Real)+1 := Nat.lt_floor_add_one _
    have hl : (k : NNReal) ≤ (n : NNReal)*t := by exact_mod_cast hk
    have hu : (n : NNReal)*t ≤ ((k+1 : Nat) : NNReal) := by
      exact_mod_cast hk'.le
    have hgl := hgMono hl
    have hgu := hgMono hu
    rw [← mul_one (k : NNReal),hgNat,hgNat] at hgl
    rw [← mul_one ((k+1 : Nat) : NNReal),hgNat,hgNat] at hgu
    have hlow := mul_le_mul_of_nonneg_right hk hq
    have hhigh := mul_le_mul_of_nonneg_right hk'.le hq
    have habs : |(n : Real)*(g t-(t : Real)*g 1)| ≤ g 1 := by
      rw [abs_le]
      push_cast at hgu
      constructor <;> nlinarith only [hgl,hgu,hlow,hhigh]
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at habs
    exact (not_lt_of_ge habs) hbig
  have he (t : NNReal) : p t = ENNReal.ofReal (Real.exp (-g 1*(t : Real))) := by
    have h : -g 1*(t : Real) = Real.log (f t) := by
      have hlin := hgLin t
      dsimp [g] at hlin ⊢
      linarith only [hlin]
    rw [h,Real.exp_log (hfPos t)]
    exact (ENNReal.ofReal_toReal (hFin t)).symm
  refine ⟨g 1,hq,he,?_⟩
  constructor
  · rintro ⟨t,ht⟩
    by_contra! hn
    have hz : g 1 = 0 := le_antisymm hn hq
    rw [he t,hz] at ht
    simp at ht
  · intro h
    refine ⟨1,?_⟩
    rw [he]
    simp only [NNReal.coe_one,mul_one]
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : Real) < 1)).mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
