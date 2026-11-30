-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.two_phase_threshold_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:48:11.330021+00:00
-- url     : https://prove2.me/submissions/ffcf2365-9a6c-4de4-b39e-4726c50086c6

import Theorems.hex_da.hex_bb.Thm_ChenCapacityTerminals_Exact_Arb_rooted_min_below_iff_density
import Theorems.hex_91.hex_93.Thm_ChenCapacityTerminals_Exact_Arb_integral_assignment_iff

set_option autoImplicit false

open Finset

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (x y : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (hloop : ∀ e, x e ≠ y e)
    (q : ℝ) (hq : 0 ≤ q) (hcZ : ∀ e, ∃ n : ℤ, c e = n) (hqZ : ∃ n : ℤ, q = n) :
    -- an integral assignment: shares a e to x e and c e - a e to y e, every load at most q
    let feasible : (E → ℝ) → Prop := fun a =>
      (∀ e, 0 ≤ a e ∧ a e ≤ c e ∧ ∃ n : ℤ, a e = n) ∧
        ∀ v, (univ.filter fun e => x e = v).sum a +
          (univ.filter fun e => y e = v).sum (fun e => c e - a e) ≤ q
    -- the directed network of the second phase has a nonempty rooted side of value below q
    let low : (E → ℝ) → Prop := fun a =>
      ∃ U : Finset V, U.Nonempty ∧
        ((U.sum fun v => q - univ.sum fun e =>
            (if x e = v then a e else 0) + (if y e = v then c e - a e else 0)) +
          (univ.sum fun e => if y e ∉ U ∧ x e ∈ U then a e else 0) +
          (univ.sum fun e => if x e ∉ U ∧ y e ∈ U then c e - a e else 0)) < q
    -- the fractional arboricity exceeds q iff the first phase is infeasible, or an integral
    -- assignment exists and the rooted minimum of the second phase is below q ...
    ((∃ U : Finset V, 2 ≤ U.card ∧
      q < (univ.sum fun e => if x e ∈ U ∧ y e ∈ U then c e else 0) / ((U.card : ℝ) - 1)) ↔
      ((¬ ∃ a, feasible a) ∨ ∃ a, feasible a ∧ low a)) ∧
    -- ... and for every integral assignment the second phase decides the threshold
    ∀ a, feasible a → (low a ↔ ∃ U : Finset V, 2 ≤ U.card ∧
      q < (univ.sum fun e => if x e ∈ U ∧ y e ∈ U then c e else 0) / ((U.card : ℝ) - 1)) := by
  intro feasible low
  have hroot : ∀ a, low a ↔ ∃ U : Finset V, 2 ≤ U.card ∧
      q < (univ.sum fun e => if x e ∈ U ∧ y e ∈ U then c e else 0) / ((U.card : ℝ) - 1) :=
    fun a => ChenCapacityTerminals.Exact.Arb.rooted_min_below_iff_density univ x y c a q
      (fun e _ => hloop e)
  have hassign := ChenCapacityTerminals.Exact.Arb.integral_assignment_iff x y c hc q hq hcZ hqZ
  refine ⟨⟨?_, ?_⟩, fun a _ => hroot a⟩
  · intro hd
    by_cases hf : ∃ a, feasible a
    · obtain ⟨a, ha⟩ := hf
      exact Or.inr ⟨a, ha, (hroot a).mpr hd⟩
    · exact Or.inl hf
  · rintro (h | ⟨a, _, hl⟩)
    · -- infeasible: some U carries more than q |U| of internal weight
      have : ¬ ∀ U : Finset V, (univ.filter fun e => x e ∈ U ∧ y e ∈ U).sum c ≤ q * U.card :=
        fun hall => h (hassign.mpr hall)
      push Not at this
      obtain ⟨U, hU⟩ := this
      rw [sum_filter] at hU
      have h2 : 2 ≤ U.card := by
        by_contra hlt
        push Not at hlt
        have hle : U.card ≤ 1 := by omega
        have hzero : (univ.sum fun e => if x e ∈ U ∧ y e ∈ U then c e else 0) = 0 := by
          apply sum_eq_zero
          intro e _
          rw [if_neg]
          rintro ⟨hx, hy⟩
          exact hloop e (card_le_one.mp hle _ hx _ hy)
        rw [hzero] at hU
        have : (0 : ℝ) ≤ q * U.card := mul_nonneg hq (Nat.cast_nonneg _)
        linarith
      refine ⟨U, h2, ?_⟩
      have h2R : (2 : ℝ) ≤ U.card := by exact_mod_cast h2
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    · exact (hroot a).mp hl
