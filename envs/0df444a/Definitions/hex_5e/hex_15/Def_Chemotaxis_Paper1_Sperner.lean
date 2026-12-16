-- Prove2me | Definitions.hex_5e.hex_15.Def_Chemotaxis_Paper1_Sperner
-- name    : Chemotaxis_Paper1_Sperner
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:51.554464+00:00
-- url     : https://prove2.me/theorems/5e1579f0-e119-58d3-a375-0e438bf92979
-- title:
--   Parity form of the two-dimensional Sperner lemma
-- statement:
--   Consider a finite triangulation with designated door edges and rainbow triangles, meaning triangles with all three vertex labels. Assume the local parity identity that a triangle has an odd number of door edges exactly when it is rainbow. Assume that interior door edges have even triangle incidence, boundary door edges have odd triangle incidence, and the number of boundary door edges is odd. Then
--   $$
--   \#\{\text{rainbow triangles}\}\equiv1\pmod 2.
--   $$
--
--   The auxiliary result gives an odd count of rainbow triangles and hence guarantees the existence of at least one.
-- source:
--   Chemotaxis/Paper1/Sperner.lean, lines 64-148, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.ZMod.Basic

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Finset
/-- **Abstract 2-D combinatorial Sperner lemma.**  Given a triangulation (`T` triangles,
`E` edges) with a door predicate and a rainbow predicate satisfying the local heart
identity, the even-interior / odd-boundary door incidence, and an odd boundary-door count,
the number of rainbow triangles is **odd** (in particular there is a rainbow triangle). -/
theorem sperner_two_dim_combinatorial
    {Δ ε : Type*}
    (T : Finset Δ) (E : Finset ε)
    (bounds : Δ → ε → Prop) [DecidableRel bounds]
    (isDoor : ε → Prop) [DecidablePred isDoor]
    (isBoundary : ε → Prop) [DecidablePred isBoundary]
    (isRainbow : Δ → Prop) [DecidablePred isRainbow]
    -- heart: a triangle's door-edge count is odd iff it is rainbow
    (hheart : ∀ t ∈ T, Odd (E.filter (fun e => bounds t e ∧ isDoor e)).card ↔ isRainbow t)
    -- each non-boundary door bounds an even number of triangles
    (hinterior : ∀ e ∈ E, isDoor e → ¬ isBoundary e →
        Even (T.filter (fun t => bounds t e)).card)
    -- each boundary door bounds an odd number of triangles
    (hboundaryOdd : ∀ e ∈ E, isDoor e → isBoundary e →
        Odd (T.filter (fun t => bounds t e)).card)
    -- the number of boundary doors is odd (= 1-D Sperner on the bottom edge)
    (hboundaryCount : Odd (E.filter (fun e => isDoor e ∧ isBoundary e)).card) :
    Odd (T.filter isRainbow).card := by
  classical
  -- Restrict the incidence relation to door-edges.
  set r : Δ → ε → Prop := fun t e => bounds t e ∧ isDoor e with hr
  -- Double-count incidences `(t, e)` with `t ∈ T`, `e ∈ E`, `e` a door bounding `t`.
  have hswap :
      ∑ t ∈ T, (E.filter (r t)).card = ∑ e ∈ E, (T.filter (fun t => r t e)).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (r := r) (s := T) (t := E)
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using this
  -- Work modulo 2 (in `ZMod 2`): a `card` is odd iff its cast is `1`.
  -- LHS parity: number of triangles with an odd door-count = number of rainbow triangles.
  have hLHS : (∑ t ∈ T, (E.filter (r t)).card : ZMod 2)
      = ((T.filter isRainbow).card : ZMod 2) := by
    rw [natCast_card_filter isRainbow T]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    -- (E.filter (r t)).card mod 2 = indicator of rainbow t
    have hiff : Odd (E.filter (r t)).card ↔ isRainbow t := hheart t ht
    by_cases hR : isRainbow t
    · simp only [hR, if_true]
      have : Odd (E.filter (r t)).card := hiff.mpr hR
      exact ZMod.natCast_eq_one_iff_odd.mpr this
    · simp only [hR, if_false]
      have hEven : ¬ Odd (E.filter (r t)).card := fun h => hR (hiff.mp h)
      rw [Nat.not_odd_iff_even] at hEven
      exact ZMod.natCast_eq_zero_iff_even.mpr hEven
  -- RHS parity: each door bounds (interior: even, boundary: odd) triangles; non-doors give 0.
  have hRHS : (∑ e ∈ E, (T.filter (fun t => r t e)).card : ZMod 2)
      = ((E.filter (fun e => isDoor e ∧ isBoundary e)).card : ZMod 2) := by
    rw [natCast_card_filter (fun e => isDoor e ∧ isBoundary e) E]
    refine Finset.sum_congr rfl (fun e he => ?_)
    by_cases hd : isDoor e
    · by_cases hb : isBoundary e
      · -- boundary door: odd count, indicator 1
        simp only [hd, hb, and_true, if_true]
        have : Odd (T.filter (fun t => r t e)).card := by
          have : (T.filter (fun t => r t e)) = (T.filter (fun t => bounds t e)) := by
            apply Finset.filter_congr; intro t _; simp [hr, hd]
          rw [this]; exact hboundaryOdd e he hd hb
        exact ZMod.natCast_eq_one_iff_odd.mpr this
      · -- interior door: even count, indicator 0
        simp only [hd, hb, and_false, if_false]
        have hEven : Even (T.filter (fun t => r t e)).card := by
          have : (T.filter (fun t => r t e)) = (T.filter (fun t => bounds t e)) := by
            apply Finset.filter_congr; intro t _; simp [hr, hd]
          rw [this]; exact hinterior e he hd hb
        exact ZMod.natCast_eq_zero_iff_even.mpr hEven
    · -- non-door: r t e false, count 0, indicator 0
      simp only [hd, false_and, if_false]
      have hzero : (T.filter (fun t => r t e)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro t _; simp [hr, hd]
      rw [hzero, Finset.card_empty, Nat.cast_zero]
  -- Cast the double-count identity into `ZMod 2`.
  have hswapZ : (∑ t ∈ T, (E.filter (r t)).card : ZMod 2)
      = (∑ e ∈ E, (T.filter (fun t => r t e)).card : ZMod 2) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hswap]
  -- Combine: rainbow count ≡ boundary-door count ≡ 1 (mod 2).
  have key : ((T.filter isRainbow).card : ZMod 2)
      = ((E.filter (fun e => isDoor e ∧ isBoundary e)).card : ZMod 2) := by
    rw [← hLHS, hswapZ, hRHS]
  have hbd : ((E.filter (fun e => isDoor e ∧ isBoundary e)).card : ZMod 2) = 1 :=
    ZMod.natCast_eq_one_iff_odd.mpr hboundaryCount
  rw [hbd] at key
  exact ZMod.natCast_eq_one_iff_odd.mp key
end Chemotaxis.Paper1
end


