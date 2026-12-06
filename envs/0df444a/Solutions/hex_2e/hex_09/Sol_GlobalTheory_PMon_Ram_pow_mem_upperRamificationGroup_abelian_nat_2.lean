-- Prove2me | solution 2 for GlobalTheory.PMon.Ram.pow_mem_upperRamificationGroup_abelian_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:48:33.654075+00:00
-- url     : https://prove2.me/submissions/06c7c809-3ba6-41ae-9707-c0e18259d24f

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowPrimeMemUnitFiltrationUnitsMinStatement
import Definitions.hex_a8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMemUpperRamificationGroupAbelianNat
import Theorems.hex_58.hex_8d.Thm_GlobalTheory_T_pow_prime_mem_unitFiltrationUnits_min
import Theorems.hex_47.hex_07.Thm_GroundTheory_LocalField_map_unitFiltrationUnits_restrictAb_localArtinMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram
namespace GlobalTheory.PMon.Ram
theorem _root_.solution :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (M : IntermediateField F (SeparableClosure F)) [FiniteDimensional F ↥M] [IsAbelianGalois F ↥M] (p e n : ℕ),
      OrdIs F p e → ∀ σ ∈ upperRamificationGroup F ↥M (n : ℝ),
        σ ^ p ∈ upperRamificationGroup F ↥M ((min (2 * n) (n + e) : ℕ) : ℝ) := by
  intro F _ _ _ _ M _ _ p e n h σ hσ
  rw [← map_unitFiltrationUnits_restrictAb_localArtinMap (Ω := SeparableClosure F) M n] at hσ
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hσ
  rw [← map_unitFiltrationUnits_restrictAb_localArtinMap (Ω := SeparableClosure F) M
    (min (2 * n) (n + e)), ← map_pow]
  exact Subgroup.mem_map_of_mem _ (GlobalTheory.T.pow_prime_mem_unitFiltrationUnits_min F p e n h x hx)
end GlobalTheory.PMon.Ram
