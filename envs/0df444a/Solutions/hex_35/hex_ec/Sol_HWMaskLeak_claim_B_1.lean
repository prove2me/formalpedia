-- Prove2me | solution 1 for HWMaskLeak.claim_B_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:25:33.523136+00:00
-- url     : https://prove2.me/submissions/620bfc1d-d740-4b13-97b4-04c21ebbd72c

import Mathlib
import Definitions.hex_38.hex_1e.Def_HWMaskLeak_fhat

open HWMaskLeak

namespace P2M_35ec082b

open Finset

lemma parseval (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (z : ZMod N → ℂ) :
    ∑ x : ZMod N, ‖∑ t ∈ S, z t * ZMod.stdAddChar (-(x * t))‖ ^ 2 =
      (N : ℝ) * ∑ t ∈ S, ‖z t‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ w : ℂ, ((‖w‖ : ℂ)) ^ 2 = w * (starRingEnd ℂ) w := fun w => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp_rw [h1, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  have h2 : ∀ x s : ZMod N, (starRingEnd ℂ) (ZMod.stdAddChar (-(x * s))) =
      ZMod.stdAddChar (x * s) := by
    intro x s
    rw [AddChar.map_neg_eq_conj, Complex.conj_conj]
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.sum_comm]
  have h3 : ∀ s, ∑ x : ZMod N, z t * ZMod.stdAddChar (-(x * t)) *
      ((starRingEnd ℂ) (z s) * ZMod.stdAddChar (x * s)) =
      z t * (starRingEnd ℂ) (z s) * (((if s - t = 0 then Fintype.card (ZMod N) else 0 : ℕ)) : ℂ) := by
    intro s
    rw [← AddChar.sum_mulShift (s - t) (ZMod.isPrimitive_stdAddChar N)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : ZMod.stdAddChar (-(x * t)) * ZMod.stdAddChar (x * s) =
        ZMod.stdAddChar (x * (s - t)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [← this]; ring
  simp_rw [h3, sub_eq_zero, ZMod.card]
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq', ht, if_true]
  ring

end P2M_35ec082b

theorem solution (N : ℕ) [NeZero N] {ι : Type*} [Fintype ι] (f : ι → ZMod N → ℂ)
    (z : ZMod N → ℂ) :
    ∑ ω, ‖∑ t ∈ Finset.univ.filter (fun t : ZMod N => t ≠ 0), z t * fhat N (f ω) t‖ ≤
        Real.sqrt ((1 / (N : ℝ)) * ∑ x, (∑ ω, ‖f ω x‖) ^ 2) *
          Real.sqrt (∑ t ∈ Finset.univ.filter (fun t : ZMod N => t ≠ 0), ‖z t‖ ^ 2) ∧
      Real.sqrt ((1 / (N : ℝ)) * ∑ x, (∑ ω, ‖f ω x‖) ^ 2) *
          Real.sqrt (∑ t ∈ Finset.univ.filter (fun t : ZMod N => t ≠ 0), ‖z t‖ ^ 2) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun x => ∑ ω, ‖f ω x‖) *
          Real.sqrt (∑ t ∈ Finset.univ.filter (fun t : ZMod N => t ≠ 0), ‖z t‖ ^ 2) := by
  set S := Finset.univ.filter (fun t : ZMod N => t ≠ 0) with hS
  set F : ZMod N → ℝ := fun x => ∑ ω, ‖f ω x‖ with hF
  set Z : ZMod N → ℂ := fun x => ∑ t ∈ S, z t * ZMod.stdAddChar (-(x * t)) with hZ
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key1 : ∀ ω, ∑ t ∈ S, z t * fhat N (f ω) t = (1 / (N : ℂ)) * ∑ x, f ω x * Z x := by
    intro ω
    simp only [fhat, hZ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun x _ => ?_))
    ring
  have key2 : ∀ ω, ‖∑ t ∈ S, z t * fhat N (f ω) t‖ ≤
      (1 / (N : ℝ)) * ∑ x, ‖f ω x‖ * ‖Z x‖ := by
    intro ω
    rw [key1, norm_mul]
    have : ‖(1 / (N : ℂ))‖ = 1 / (N : ℝ) := by simp
    rw [this]
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have key3 : ∑ ω, ‖∑ t ∈ S, z t * fhat N (f ω) t‖ ≤ (1 / (N : ℝ)) * ∑ x, F x * ‖Z x‖ := by
    calc _ ≤ ∑ ω, (1 / (N : ℝ)) * ∑ x, ‖f ω x‖ * ‖Z x‖ :=
          Finset.sum_le_sum (fun ω _ => key2 ω)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp [hF, Finset.sum_mul]
  have CS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ F (fun x => ‖Z x‖)
  have PS : ∑ x, ‖Z x‖ ^ 2 = (N : ℝ) * ∑ t ∈ S, ‖z t‖ ^ 2 := P2M_35ec082b.parseval N S z
  constructor
  · calc _ ≤ (1 / (N : ℝ)) * ∑ x, F x * ‖Z x‖ := key3
      _ ≤ (1 / (N : ℝ)) * (√(∑ x, F x ^ 2) * √(∑ x, ‖Z x‖ ^ 2)) := by gcongr
      _ = √((1 / (N : ℝ)) * ∑ x, F x ^ 2) * √(∑ t ∈ S, ‖z t‖ ^ 2) := by
        rw [PS, Real.sqrt_mul hN.le, Real.sqrt_mul (by positivity)]
        have hsN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN.le
        have hsN0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN
        have h1N : √(1 / (N : ℝ)) = 1 / √(N : ℝ) := by
          rw [one_div, Real.sqrt_inv, one_div]
        rw [h1N]
        field_simp
        rw [Real.sq_sqrt hN.le]
        ring
  · apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    set M := Finset.univ.sup' Finset.univ_nonempty F with hMdef
    have hM : ∀ x, F x ≤ M := fun x => Finset.le_sup' F (Finset.mem_univ x)
    have hF0 : ∀ x, 0 ≤ F x := fun x => Finset.sum_nonneg (fun ω _ => norm_nonneg _)
    have hM0 : 0 ≤ M := (hF0 0).trans (hM 0)
    calc √((1 / (N : ℝ)) * ∑ x, F x ^ 2) ≤ √(M ^ 2) := by
          apply Real.sqrt_le_sqrt
          calc (1 / (N : ℝ)) * ∑ x, F x ^ 2 ≤ (1 / (N : ℝ)) * ∑ _x : ZMod N, M ^ 2 := by
                gcongr with x
                exact hM x
            _ = M ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
                field_simp
      _ = M := Real.sqrt_sq hM0
