-- Prove2me | solution 1 for Erdos128.Slab.exists_half_avg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:50:35.424944+00:00
-- url     : https://prove2.me/submissions/99f06d40-6e6a-436e-b73b-4f216fd14c4a

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab
import Theorems.hex_9e.hex_f2.Thm_Erdos128_Slab_half_target

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in
theorem solution {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (π : Fin 5 → V → Fin 5)
    (hF : Feasible π x) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ (∑ i, (1 / 2 - pairW (π i) x i) * pairW (π i) x i) / 10 + Bbar G π x := by
  set cost : Fin 5 → Bool → ℝ := fun i b =>
    (1 / 2 - pairW (π i) x i) * (if b then mass (π i) x (i + 2) else mass (π i) x i) +
      badIn G (π i) (if b then {i, i + 2, i + 3} else {i, i + 2, i + 4}) x with hcost
  have key : ∀ i b, ∃ y : V → ℝ, ((∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2) ∧
      edgeW G y ≤ cost i b := by
    intro i b
    obtain ⟨y, hy, hys, hyw⟩ := half_target (G := G) hx0 (π i) i b (hF i).1 (hF i).2.1 (hF i).2.2
    exact ⟨y, ⟨hy, hys⟩, hyw⟩
  choose Y hY hYw using key
  set R := (∑ i, (1 / 2 - pairW (π i) x i) * pairW (π i) x i) / 10 + Bbar G π x with hR
  by_contra hne
  push Not at hne
  have hlt : ∀ i, 2 * R < cost i true + cost i false := fun i => by
    have h1 := hne (Y i true) (hY i true).1 (hY i true).2
    have h2 := hne (Y i false) (hY i false).1 (hY i false).2
    linarith [hYw i true, hYw i false]
  have hsum : ∑ _i : Fin 5, 2 * R < ∑ i, (cost i true + cost i false) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => hlt i
  have hcalc : ∑ i, (cost i true + cost i false) = 10 * R := by
    simp only [hcost, hR, Bbar, pairW, if_true, Bool.false_eq_true, if_false]
    rw [mul_add, mul_div_cancel₀ _ (by norm_num : (10 : ℝ) ≠ 0),
      mul_div_cancel₀ _ (by norm_num : (10 : ℝ) ≠ 0), ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith
