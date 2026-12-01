-- Prove2me | solution 1 for Kyprianou.Ch06.continuousClockDelayedContactMeshTelescope
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:08:31.062948+00:00
-- url     : https://prove2.me/submissions/d0e9b3bd-1d4b-419f-adf6-6cc8993bf75b

import Theorems.hex_74.hex_07.Thm_Kyprianou_Ch06_continuousClockCappedDelayedInverseValue
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false



namespace Kyprianou.Ch06
theorem solution_aux {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w))
    (hc : Continuous (fun t => L t w)) (hz : L 0 w = 0)
    (d b : NNReal) (T : ℕ → WithTop NNReal) (h0 : T 0 = 0)
    (hT : ∀ n, T (n+1) =
      if T n = ⊤ then ⊤
      else inverseLocalTime L (L ((T n).untopD 0+d) w) w) :
    (∀ n : ℕ, (((n:NNReal)*d : NNReal):WithTop NNReal) ≤ T n) ∧
    ∀ N : ℕ, b ≤ (N:NNReal)*d →
      (∑ n ∈ Finset.range N,
        ((L (min ((min (T n) (b:WithTop NNReal)).untopD b+d) b) w : ℝ) -
          (L ((min (T n) (b:WithTop NNReal)).untopD b) w : ℝ))) = (L b w : ℝ) := by
  have hstep : ∀ n, T n + (d : WithTop NNReal) ≤ T (n+1) := by
    intro n
    by_cases h : T n = ⊤
    · rw [hT n, if_pos h]; exact le_top
    · obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp h
      rw [hT n, if_neg h, ← hx]
      show ((x : WithTop NNReal) + (d : WithTop NNReal)) ≤ inverseLocalTime L (L (x + d) w) w
      unfold inverseLocalTime
      apply le_sInf
      rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_setOf_eq] at ht
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      by_contra hlt
      push_neg at hlt
      exact absurd (hm hlt.le) (not_le.mpr ht)
  have hmono : ∀ n, T n ≤ T (n+1) := fun n => le_trans le_self_add (hstep n)
  have part1 : ∀ n : ℕ, (((n:NNReal)*d : NNReal):WithTop NNReal) ≤ T n := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      refine le_trans ?_ (hstep n)
      rw [show (((((n+1 : ℕ)):NNReal)*d : NNReal) : WithTop NNReal) =
        (((n:NNReal)*d : NNReal) : WithTop NNReal) + (d : WithTop NNReal) by
          rw [← WithTop.coe_add]; congr 1; push_cast; ring]
      exact add_le_add_left ih _
  refine ⟨part1, ?_⟩
  intro N hN
  set S : ℕ → NNReal := fun n => (min (T n) (b:WithTop NNReal)).untopD b with hS
  have key : ∀ n, L (min (S n + d) b) w = L (S (n+1)) w := by
    intro n
    simp only [hS]
    by_cases h : T n = ⊤
    · have h1 : T (n+1) = ⊤ := by rw [hT n, if_pos h]
      rw [h, h1, min_top_left]
      show L (min (b + d) b) w = L b w
      rw [min_eq_right le_self_add]
    · obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp h
      have hTn1 : T (n+1) = inverseLocalTime L (L (x+d) w) w := by
        rw [hT n, if_neg h, ← hx]; rfl
      by_cases hbx : b ≤ x
      · have h1 : (b : WithTop NNReal) ≤ T (n+1) :=
          le_trans (WithTop.coe_le_coe.mpr hbx) (by rw [hx]; exact hmono n)
        rw [← hx, min_eq_right (WithTop.coe_le_coe.mpr hbx), min_eq_right h1]
        show L (min (b + d) b) w = L b w
        rw [min_eq_right le_self_add]
      · push_neg at hbx
        rw [← hx, min_eq_left (WithTop.coe_le_coe.mpr hbx.le), hTn1,
          continuousClockCappedDelayedInverseValue L w hm hc hz (x+d) b]
        rfl
  have hS0 : S 0 = 0 := by
    simp only [hS, h0]; rw [min_eq_left (by exact WithTop.coe_le_coe.mpr bot_le)]; rfl
  have hSN : S N = b := by
    simp only [hS]
    have : (b : WithTop NNReal) ≤ T N := le_trans (WithTop.coe_le_coe.mpr hN) (part1 N)
    rw [min_eq_right this]; rfl
  have hsum : (∑ n ∈ Finset.range N,
      ((L (min ((min (T n) (b:WithTop NNReal)).untopD b+d) b) w : ℝ) -
        (L ((min (T n) (b:WithTop NNReal)).untopD b) w : ℝ))) =
      ∑ n ∈ Finset.range N, ((L (S (n+1)) w : ℝ) - (L (S n) w : ℝ)) := by
    apply Finset.sum_congr rfl; intro n _
    rw [← key n]
  rw [hsum, Finset.sum_range_sub (fun n => (L (S n) w : ℝ)), hSN, hS0, hz]
  simp
end Kyprianou.Ch06

open Kyprianou.Ch06 in
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w))
    (hc : Continuous (fun t => L t w)) (hz : L 0 w = 0)
    (d b : NNReal) (T : ℕ → WithTop NNReal) (h0 : T 0 = 0)
    (hT : ∀ n, T (n+1) =
      if T n = ⊤ then ⊤
      else inverseLocalTime L (L ((T n).untopD 0+d) w) w) :
    (∀ n : ℕ, (((n:NNReal)*d : NNReal):WithTop NNReal) ≤ T n) ∧
    ∀ N : ℕ, b ≤ (N:NNReal)*d →
      (∑ n ∈ Finset.range N,
        ((L (min ((min (T n) (b:WithTop NNReal)).untopD b+d) b) w : ℝ) -
          (L ((min (T n) (b:WithTop NNReal)).untopD b) w : ℝ))) = (L b w : ℝ) :=
  Kyprianou.Ch06.solution_aux L w hm hc hz d b T h0 hT

