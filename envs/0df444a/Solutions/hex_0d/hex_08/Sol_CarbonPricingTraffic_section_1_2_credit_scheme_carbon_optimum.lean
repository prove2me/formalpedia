-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_credit_scheme_carbon_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:05:08.861503+00:00
-- url     : https://prove2.me/submissions/c5a4847f-fc12-4c0a-83af-31b5cc3a60bc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_55.hex_8e.Thm_CarbonPricingTraffic_section_1_2_pigouvian_carbon_tolls

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (g0 : N.Path → ℝ) (σ : ℝ) (xs : N.Flow)
    (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    let κ : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), θ e + σ * g0 ip
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip + σ * N.G1 g0 xs ≤
      ∑ ip, τ y ip * y ip + σ * N.G1 g0 y) →
      N.IsMarketEquilibrium τ κ (N.G1 κ xs) xs 1 := by
  intro load τ θ κ hopt
  have hW := section_1_2_pigouvian_carbon_tolls N uses t t' ht g0 σ xs hxs hopt
  refine ⟨zero_le_one, ⟨hW.1, fun i p q hp => ?_⟩, le_rfl, by ring⟩
  have h := hW.2 i p q hp
  have e : ∀ ip, Inst.pricedCost τ (N.single κ) (fun _ => (1 : ℝ)) xs ip =
      τ xs ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e + σ * g0 ip := by
    intro ip
    simp only [Inst.pricedCost, Inst.single, Fintype.sum_unique, κ, one_mul]
    ring
  rw [e, e]
  exact h
