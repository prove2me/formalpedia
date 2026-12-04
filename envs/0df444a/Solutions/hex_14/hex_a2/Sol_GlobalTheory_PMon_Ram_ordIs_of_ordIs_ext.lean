-- Prove2me | solution 1 for GlobalTheory.PMon.Ram.ordIs_of_ordIs_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:41:44.471726+00:00
-- url     : https://prove2.me/submissions/35f446a3-89b1-44d2-b96e-c28d674de7b1

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_0f.hex_cb.Def_GroundTheory_LocalFields_LowerIndex
import Definitions.hex_a0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationOfPrimeOfGaloisExtension
import Theorems.hex_e1.hex_52.Thm_GroundTheory_LocalField_addVal_algebraMap_integer
import Theorems.hex_ab.hex_87.Thm_GroundTheory_LocalField_card_lowerRamificationGroup_zero
import Theorems.hex_7c.hex_99.Thm_GroundTheory_LocalField_ramificationIndex_pos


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
theorem _root_.solution : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E : ℕ), OrdIs L p E → ∃ e : ℕ, OrdIs F p e ∧ E = ramificationIndex F L * e ∧ ramificationIndex F L = Nat.card ↥(lowerRamificationGroup F L 0) := by
  intro F L _ _ _ _ _ _ _ _ _ _ _ _ p E h
  unfold OrdIs at h ⊢
  have hmap := addVal_algebraMap_integer F L (p : 𝒪[F])
  rw [map_natCast] at hmap
  rw [hmap] at h
  have hne : IsDiscreteValuationRing.addVal 𝒪[F] (p : 𝒪[F]) ≠ ⊤ := by
    intro ht
    rw [ht, ENat.mul_top (by exact_mod_cast (ramificationIndex_pos F L).ne')] at h
    exact ENat.coe_ne_top E h.symm
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨e, he.symm, ?_, (card_lowerRamificationGroup_zero F L).symm⟩
  rw [← he] at h
  exact_mod_cast h.symm
end GlobalTheory.PMon.Ram
