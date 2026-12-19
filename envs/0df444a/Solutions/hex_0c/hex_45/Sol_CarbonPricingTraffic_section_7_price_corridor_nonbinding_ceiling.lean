-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_nonbinding_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:45:29.217914+00:00
-- url     : https://prove2.me/submissions/fe11f498-771a-4470-a81c-f948ee229530

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_93.Thm_CarbonPricingTraffic_section_7_price_corridor_equilibrium_flow_unique

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B hi : J → ℝ)
    (ls : J → ℝ) (xstar : N.Flow) (hls : ∀ j, 0 ≤ ls j)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (Inst.totalExt (Inst.constExt g) j xstar - B j) = 0)
    (hhi : ∀ j, ls j ≤ hi j)
    (l : J → ℝ) (x : N.Flow) (hl : ∀ j, 0 ≤ l j ∧ l j ≤ hi j)
    (hx : x ∈ N.WE τ (Inst.constExt g) l)
    (hup : ∀ j, 0 < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x)
    (hdown : ∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j) :
    x = xstar ∧ (∀ j, Inst.totalExt (Inst.constExt g) j x ≤ B j) ∧
      ∀ j, l j * (Inst.totalExt (Inst.constExt g) j x - B j) = 0 := by
  -- the market equilibrium is a corridor equilibrium for the corridor [0, hi]
  have hupS : ∀ j, (0 : ℝ) < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar := by
    intro j hj
    rcases mul_eq_zero.mp (hcs j) with h | h
    · linarith
    · linarith
  have hdownS : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j :=
    fun j _ => hB j
  obtain ⟨hxx, -⟩ := section_7_price_corridor_equilibrium_flow_unique N τ μ hμ hsm g B
    (fun _ => 0) hi l ls x xstar hl (fun j => ⟨hls j, hhi j⟩) hx hxstar hup hdown hupS hdownS
  subst hxx
  refine ⟨rfl, hB, fun j => ?_⟩
  rcases (hl j).1.lt_or_eq with h | h
  · have := hup j h
    have := hB j
    have : Inst.totalExt (Inst.constExt g) j x - B j = 0 := by linarith
    rw [this, mul_zero]
  · rw [← h, zero_mul]
