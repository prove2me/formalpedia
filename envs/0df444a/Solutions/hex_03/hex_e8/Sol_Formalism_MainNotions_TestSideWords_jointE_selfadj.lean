-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.jointE_selfadj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:03:36.078706+00:00
-- url     : https://prove2.me/submissions/56dfb4fb-748e-4014-af54-72fa3ec54a23

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Theorems.hex_f1.hex_07.Thm_Formalism_MainNotions_TestSideWords_jointE_comm
import Theorems.hex_85.hex_8e.Thm_Formalism_MainNotions_TestSideWords_list_selfadj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → GLOps n K V) (ee : ι → (Fin n → ℤ) → Module.End K V)
variable {E ee}
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (hcomm : ∀ i i' mu mu', ee i mu * ee i' mu' = ee i' mu' * ee i mu) (B : V → V → K)
    (hB : ∀ i mu F G, B (ee i mu F) G = B F (ee i mu G)) (ka : ι → Fin n → ℤ) (F G : V) :
    B (jointE ee ka F) G = B F (jointE ee ka G) := by
  refine list_selfadj B _ (jointE_comm hcomm ka) ?_ F G
  intro a ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact hB i (ka i)
end Formalism.MainNotions.TestSideWords
