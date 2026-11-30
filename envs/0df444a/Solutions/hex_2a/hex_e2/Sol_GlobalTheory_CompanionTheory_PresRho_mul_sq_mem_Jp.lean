-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.mul_sq_mem_Jp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:07:56.46804+00:00
-- url     : https://prove2.me/submissions/987a156d-2aa2-4c98-9063-51d304e69b30

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Theorems.hex_ea.hex_81.Thm_GlobalTheory_CompanionTheory_PresRho_sqSpan_le_Jp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresRho
theorem _root_.solution (u : U n) {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    u * e (j, i) ^ 2 ∈ Jp n :=
  sqSpan_le_Jp (Submodule.subset_span ⟨u, i, j, hij, rfl⟩)
end GlobalTheory.CompanionTheory.PresRho
