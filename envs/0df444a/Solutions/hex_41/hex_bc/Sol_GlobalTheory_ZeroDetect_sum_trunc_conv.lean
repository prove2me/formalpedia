-- Prove2me | solution 1 for GlobalTheory.ZeroDetect.sum_trunc_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:51.176792+00:00
-- url     : https://prove2.me/submissions/f0d90cf4-4b14-4a66-a873-ad2f6b57e06a

import Mathlib
import Definitions.hex_4a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LFunctionEqTsumOfOneLt
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.ZeroDetect
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
namespace GlobalTheory.ZeroDetect
namespace _root_.GlobalTheory.ZeroDetect
theorem _root_.solution (a f : ℕ → ℂ)
    (hf : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (D X : ℕ) :
    ∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors.filter (fun d => d ≤ D), a d) * f n
      = ∑ d ∈ Finset.Icc 1 D, a d * f d * ∑ m ∈ Finset.Icc 1 (X / d), f m := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.Icc 1 D)
    (s' := fun d => (Finset.Ioc 0 X).filter (fun n => d ∣ n))]
  · apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 0 < d := (Finset.mem_Icc.1 hd).1
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun n _ => n / d) (fun m _ => d * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨h0, hX⟩, k, rfl⟩ := hn
      have hk : 0 < k := Nat.pos_of_mul_pos_left h0
      rw [Nat.mul_div_cancel_left k hd1, Finset.mem_Icc]
      exact ⟨hk, (Nat.le_div_iff_mul_le hd1).2 (by rw [mul_comm]; exact hX)⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨Nat.mul_pos hd1 hm.1, ?_⟩, dvd_mul_right d m⟩
      have := (Nat.le_div_iff_mul_le hd1).1 hm.2
      rw [mul_comm]; exact this
    · intro n hn
      simp only [Finset.mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro m _
      exact Nat.mul_div_cancel_left m hd1
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨h0, _⟩, k, rfl⟩ := hn
      have hk : 0 < k := Nat.pos_of_mul_pos_left h0
      rw [Nat.mul_div_cancel_left k hd1, hf d k hd1 hk]
      ring
  · intro n d
    simp only [Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h0, hX⟩, ⟨hdn, -⟩, hdD⟩
      exact ⟨⟨⟨h0, hX⟩, hdn⟩, Nat.pos_of_dvd_of_pos hdn h0, hdD⟩
    · rintro ⟨⟨⟨h0, hX⟩, hdn⟩, -, hdD⟩
      exact ⟨⟨h0, hX⟩, ⟨hdn, h0.ne'⟩, hdD⟩
end _root_.GlobalTheory.ZeroDetect
end GlobalTheory.ZeroDetect
