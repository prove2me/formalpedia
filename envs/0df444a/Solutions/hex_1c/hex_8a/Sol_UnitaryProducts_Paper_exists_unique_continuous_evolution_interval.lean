-- Prove2me | solution 1 for UnitaryProducts.Paper.exists_unique_continuous_evolution_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:42:42.396492+00:00
-- url     : https://prove2.me/submissions/cd0a6b32-6c70-427f-a8e8-60b8bad56ae0

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_57.hex_73.Def_UnitaryProducts_Prose_ShiftedEvolution
public import Theorems.hex_b7.hex_f9.Thm_UnitaryProducts_Paper_exists_unique_evolution_interval
public import Theorems.hex_c2.hex_ad.Thm_UnitaryProducts_Paper_evolution_eq_of_solves_off_countable_interval

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (H : ℝ → 𝕄) (a b : ℝ) (hab : a ≤ b)
    (hH : ∀ t ∈ Icc a b, (H t).IsHermitian) (hreg : IsRegulated H a b) :
    ∃ U : ℝ → 𝕄, IsEvolution H U a b ∧
      ∀ (V : ℝ → 𝕄) (S : Set ℝ), S.Countable → ContinuousOn V (Icc a b) → V a = 1 →
        (∀ t ∈ Ioo a b, t ∉ S → HasDerivWithinAt V (-I • (H t * V t)) (Icc a b) t) →
        EqOn V U (Icc a b) := by
  obtain ⟨U, hU, _⟩ := exists_unique_evolution_interval H a b hab hH hreg
  refine ⟨U, hU, ?_⟩
  intro V S hS hVc hVa hV
  obtain ⟨hUc, hUa, _, R, hR, hUd⟩ := hU
  exact evolution_eq_of_solves_off_countable_interval S R hS hR hH hVc hUc hVa hUa hV
    (fun t ht hn ↦ hUd t (Ioo_subset_Icc_self ht) hn)
end UnitaryProducts.Paper
