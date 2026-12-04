-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.nonneg_admissible_iff_positiveDefinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:22.865689+00:00
-- url     : https://prove2.me/submissions/4a8607c1-eb29-4a58-903d-c59618c23be4

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ)
variable [Module (𝓞 E) X]
variable {H N}
omit [Module.Free ℤ X] [Module.Finite ℤ X]
namespace GlobalTheory.LocM.FJ
theorem _root_.solution (χ : Module.Dual ℤ (levelForms H N X)) : Nonneg (admitted H N X) χ ↔
    ∀ γ : levelForms H N X, (∀ y, y ≠ 0 → 0 < (γ : LinearMap.BilinForm ℤ X) y y) → 0 ≤ χ γ := by
  refine ⟨fun h γ hγ => ?_, fun h γ hγ => h γ hγ.1⟩
  have := h ((2 : ℤ) • γ) ⟨fun y hy => mul_pos two_pos (hγ y hy), fun y z => mul_dvd_mul_left _ (γ.2.2.2 y z)⟩
  rw [map_smul, smul_eq_mul] at this
  omega
end GlobalTheory.LocM.FJ
