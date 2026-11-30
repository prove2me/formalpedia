-- Prove2me | solution 1 for GroundTheory.LocalField.exists_nat_swanConductor_eq_of_artinConductor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:01:32.615266+00:00
-- url     : https://prove2.me/submissions/75ad27ba-9880-4b79-9fac-763c45f8493c

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Theorems.hex_2d.hex_8c.Thm_GroundTheory_LocalField_artinConductor_eq_codim_add_swanConductor
import Theorems.hex_19.hex_87.Thm_GroundTheory_LocalField_swanConductor_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
namespace GroundTheory.LocalField
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V) {n : ℕ}
    (hn : artinConductor ρ = n) : ∃ k : ℕ, swanConductor ρ = k := by
  have h := artinConductor_eq_codim_add_swanConductor ρ
  have hs := swanConductor_nonneg ρ
  rw [hn] at h
  set c := finrank ℂ V -
    finrank ℂ (Representation.invariants (ρ.comp (lowerRamificationGroup K L 0).subtype))
  have hc : c ≤ n := by exact_mod_cast (show (c : ℚ) ≤ n by linarith)
  refine ⟨n - c, ?_⟩
  rw [Nat.cast_sub hc]
  linarith
end GroundTheory.LocalField
