-- Prove2me | solution 1 for NetFeePlatform.InteropDominance.eq20
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:02.741981+00:00
-- url     : https://prove2.me/submissions/34ac2f60-fcab-471d-b746-76e864f8a974

import Mathlib
import Definitions.hex_93.hex_e9.Def_NetFeePlatform_Competition_Setting

open NetFeePlatform.Competition

/-- Solving the first-order condition for the fee. With `x = e^{-a}` the own weight and `E` the
rival's weight, the derivative of the profit at `a` is `-n (1 - n) (a - R)`, where
`n = x / (x + E)` and `R` is the right-hand side of (20); here `n (1 - n) = x E / (x + E)^2`. -/
private lemma foc_algebra (c γ lam a x E : ℝ) (hx : 0 < x) (hE : 0 < E)
    (h0 : (1 + γ * ((-x * (x + E) - x * -x) / (x + E) ^ 2)
            + lam * γ * ((0 * (x + E) - E * -x) / (x + E) ^ 2)) * (x / (x + E))
          + (a + γ * (x / (x + E)) + lam * γ * (E / (x + E)) - c)
            * ((-x * (x + E) - x * -x) / (x + E) ^ 2) = 0) :
    a = c + 1 / (1 - x / (x + E)) - 2 * γ * (x / (x + E)) - γ * lam * (1 - x / (x + E))
      + γ * lam * (x / (x + E)) := by
  have hxE : x + E ≠ 0 := (add_pos hx hE).ne'
  have hx' : x ≠ 0 := hx.ne'
  have hE' : E ≠ 0 := hE.ne'
  have h1 : 1 - x / (x + E) = E / (x + E) := by
    field_simp
    ring
  rw [h1]
  have key : a - (c + 1 / (E / (x + E)) - 2 * γ * (x / (x + E)) - γ * lam * (E / (x + E))
        + γ * lam * (x / (x + E)))
      = -((x + E) ^ 2 / (x * E)) *
        ((1 + γ * ((-x * (x + E) - x * -x) / (x + E) ^ 2)
            + lam * γ * ((0 * (x + E) - E * -x) / (x + E) ^ 2)) * (x / (x + E))
          + (a + γ * (x / (x + E)) + lam * γ * (E / (x + E)) - c)
            * ((-x * (x + E) - x * -x) / (x + E) ^ 2)) := by
    field_simp
    ring
  rw [h0, mul_zero] at key
  linarith

/-- The one-variable statement: if `a` maximizes
`s ↦ (s + γ n(s) + λ γ (1 - n(s)) - c) n(s)` over `ℝ`, where `n(s) = e^{-s} / (e^{-s} + E)` and
`1 - n(s) = E / (e^{-s} + E)`, then `a` satisfies the first-order condition (20). -/
private lemma foc_core (c γ lam a E : ℝ) (hE : 0 < E)
    (hmax : ∀ s : ℝ,
      (s + γ * (Real.exp (-s) / (Real.exp (-s) + E)) + lam * γ * (E / (Real.exp (-s) + E)) - c)
          * (Real.exp (-s) / (Real.exp (-s) + E))
        ≤ (a + γ * (Real.exp (-a) / (Real.exp (-a) + E)) + lam * γ * (E / (Real.exp (-a) + E)) - c)
          * (Real.exp (-a) / (Real.exp (-a) + E))) :
    a = c + 1 / (1 - Real.exp (-a) / (Real.exp (-a) + E))
      - 2 * γ * (Real.exp (-a) / (Real.exp (-a) + E))
      - γ * lam * (1 - Real.exp (-a) / (Real.exp (-a) + E))
      + γ * lam * (Real.exp (-a) / (Real.exp (-a) + E)) := by
  have hx : 0 < Real.exp (-a) := Real.exp_pos _
  have hxE : 0 < Real.exp (-a) + E := add_pos hx hE
  -- the weight `s ↦ e^{-s}` and the total weight `s ↦ e^{-s} + E`
  have hu : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-a)) a := by
    have h := (hasDerivAt_neg a).exp
    simpa using h
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-s) + E) (-Real.exp (-a)) a := hu.add_const E
  -- the own share and the rival's share
  have hn : HasDerivAt (fun s : ℝ => Real.exp (-s) / (Real.exp (-s) + E))
      ((-Real.exp (-a) * (Real.exp (-a) + E) - Real.exp (-a) * -Real.exp (-a))
        / (Real.exp (-a) + E) ^ 2) a := hu.div hd hxE.ne'
  have hm : HasDerivAt (fun s : ℝ => E / (Real.exp (-s) + E))
      ((0 * (Real.exp (-a) + E) - E * -Real.exp (-a)) / (Real.exp (-a) + E) ^ 2) a :=
    (hasDerivAt_const a E).div hd hxE.ne'
  -- the profit
  have hg : HasDerivAt (fun s : ℝ =>
      (s + γ * (Real.exp (-s) / (Real.exp (-s) + E)) + lam * γ * (E / (Real.exp (-s) + E)) - c)
          * (Real.exp (-s) / (Real.exp (-s) + E)))
      ((1 + γ * ((-Real.exp (-a) * (Real.exp (-a) + E) - Real.exp (-a) * -Real.exp (-a))
              / (Real.exp (-a) + E) ^ 2)
            + lam * γ * ((0 * (Real.exp (-a) + E) - E * -Real.exp (-a)) / (Real.exp (-a) + E) ^ 2))
          * (Real.exp (-a) / (Real.exp (-a) + E))
        + (a + γ * (Real.exp (-a) / (Real.exp (-a) + E)) + lam * γ * (E / (Real.exp (-a) + E)) - c)
          * ((-Real.exp (-a) * (Real.exp (-a) + E) - Real.exp (-a) * -Real.exp (-a))
              / (Real.exp (-a) + E) ^ 2)) a :=
    ((((hasDerivAt_id a).add (hn.const_mul γ)).add (hm.const_mul (lam * γ))).sub_const c).mul hn
  -- a global maximum is a local maximum, so the derivative vanishes there
  have hloc : IsLocalMax (fun s : ℝ =>
      (s + γ * (Real.exp (-s) / (Real.exp (-s) + E)) + lam * γ * (E / (Real.exp (-s) + E)) - c)
          * (Real.exp (-s) / (Real.exp (-s) + E))) a :=
    Filter.Eventually.of_forall hmax
  exact foc_algebra c γ lam a (Real.exp (-a)) E hx hE (hloc.hasDerivAt_eq_zero hg)

/-- Total weight after platform `j` deviates to the fee `s`: its own weight becomes `e^{-s}`,
the rival's weight is unchanged. -/
private lemma sum_update (t : Fin 2 → ℝ) (j : Fin 2) (s : ℝ) :
    ∑ k, Real.exp (-(Function.update t j s k))
      = Real.exp (-s) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Own share after the deviation. -/
private lemma demand_update_self (t : Fin 2 → ℝ) (j : Fin 2) (s : ℝ) :
    demand 0 (Function.update t j s) j
      = Real.exp (-s) / (Real.exp (-s) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k)) := by
  unfold demand
  rw [sum_update, zero_add, Function.update_self]

/-- The rival's share after the deviation. -/
private lemma erase_sum_demand_update (t : Fin 2 → ℝ) (j : Fin 2) (s : ℝ) :
    ∑ k ∈ Finset.univ.erase j, demand 0 (Function.update t j s) k
      = (∑ k ∈ Finset.univ.erase j, Real.exp (-t k))
        / (Real.exp (-s) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k)) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  unfold demand
  rw [sum_update, zero_add, Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem solution (c γ lam : ℝ) (t : Fin 2 → ℝ) (ht : NetFeePlatform.Competition.IsEquilibrium 0 c γ lam t) :
    ∀ j, t j = c + 1 / (1 - NetFeePlatform.Competition.demand 0 t j) - 2 * γ * NetFeePlatform.Competition.demand 0 t j
      - γ * lam * (1 - NetFeePlatform.Competition.demand 0 t j) + γ * lam * NetFeePlatform.Competition.demand 0 t j := by
  intro j
  -- the rival's weight is positive
  have hE : 0 < ∑ k ∈ Finset.univ.erase j, Real.exp (-t k) := by
    refine Finset.sum_pos (fun k _ => Real.exp_pos _) ?_
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    norm_num
  -- the profit of platform `j` as a function of its own fee `s`
  have hprofit : ∀ s : ℝ, profit 0 c γ lam (Function.update t j s) j
      = (s + γ * (Real.exp (-s) / (Real.exp (-s) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k)))
          + lam * γ * ((∑ k ∈ Finset.univ.erase j, Real.exp (-t k))
            / (Real.exp (-s) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k))) - c)
        * (Real.exp (-s) / (Real.exp (-s) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k))) := by
    intro s
    unfold profit
    rw [erase_sum_demand_update, demand_update_self, Function.update_self]
  -- the equilibrium share of platform `j`
  have hdem : demand 0 t j
      = Real.exp (-t j) / (Real.exp (-t j) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k)) := by
    have h := demand_update_self t j (t j)
    rwa [Function.update_eq_self] at h
  -- the equilibrium fee maximizes that function
  have hmax : ∀ s : ℝ,
      (s + γ * (Real.exp (-s) / (Real.exp (-s) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k)))
          + lam * γ * ((∑ k ∈ Finset.univ.erase j, Real.exp (-t k))
            / (Real.exp (-s) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k))) - c)
        * (Real.exp (-s) / (Real.exp (-s) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k)))
      ≤ (t j + γ * (Real.exp (-t j) / (Real.exp (-t j) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k)))
          + lam * γ * ((∑ k ∈ Finset.univ.erase j, Real.exp (-t k))
            / (Real.exp (-t j) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k))) - c)
        * (Real.exp (-t j) / (Real.exp (-t j) + ∑ k ∈ Finset.univ.erase j, Real.exp (-t k))) := by
    intro s
    have h := ht j s
    have h' := hprofit (t j)
    rw [Function.update_eq_self] at h'
    rw [hprofit s, h'] at h
    exact h
  rw [hdem]
  exact foc_core c γ lam (t j) _ hE hmax
