-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.theta_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:44:00.308801+00:00
-- url     : https://prove2.me/submissions/bdf308c1-2754-42fa-9d9a-b7ab14503115

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Theorems.hex_0b.hex_52.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_val
import Theorems.hex_61.hex_24.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_upSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution (σ : L →+* L) {g : GL (Fin n) L} (hg : g ∈ (upSub : Subgroup (GL (Fin n) L))) :
    theta σ g ∈ (upSub : Subgroup (GL (Fin n) L)) := by
  have h := mem_upSub.1 (upSub.inv_mem hg)
  refine mem_upSub.2 ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [theta_val]
    show σ _ = 0
    rw [h.1 _ _ (Fin.rev_lt_rev.2 hij), map_zero]
  · rw [theta_val]
    show σ _ = 1
    rw [h.2, map_one]
end GlobalTheory.CompanionTheory.IwUnit
