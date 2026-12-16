-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RenumDS.mem_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:08.301363+00:00
-- url     : https://prove2.me/submissions/fca31bac-5e9c-4939-a816-0e0e3ce61cc3

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_8c.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ExistsExpUnitary
import Definitions.hex_95.hex_3e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContinuousUnitsRenSymm
import Theorems.hex_42.hex_e9.Thm_GlobalTheory_CompanionTheory_RenumDS_ren_one
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RenumDS
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RenumDS
theorem _root_.solution {ε : Fin n → Bool} (r : Equiv.Perm (Fin n)) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Kset ε) :
    ren r g ∈ Kset (ε ∘ r) := by
  obtain ⟨hu, hc⟩ := hg
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hu ⊢
    rw [ren_ct, ← ren_mul, hu, ren_one]
  · rw [ren_Jm, ← ren_mul, ← ren_mul, hc]
end GlobalTheory.CompanionTheory.RenumDS
