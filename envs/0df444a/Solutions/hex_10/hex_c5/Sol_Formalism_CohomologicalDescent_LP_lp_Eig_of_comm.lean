-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lp_Eig_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:38:54.649301+00:00
-- url     : https://prove2.me/submissions/ce36ba67-0e9b-41f9-9e33-b60974538199

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive
import Theorems.hex_c8.hex_58.Thm_Formalism_CohomologicalDescent_LP_lp_mem_Eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable {K N : Type} {q : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup N] [Module K N]
variable {n : ℕ} {D ε : ℕ → Fin q → Fin q → Module.End K N} {B : LinearMap.BilinForm K N}
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution (j : ℕ) (κ : ℕ → Fin q → ℕ) (X : Module.End K N) (hX : ∀ i ≤ j, Commute (casOp (D i)) X)
    (z : N) (hz : z ∈ Eig D j κ) : X z ∈ Eig D j κ := by
  rw [lp_mem_Eig] at hz ⊢
  intro i hi
  rw [← Module.End.mul_apply, (hX i hi).eq, Module.End.mul_apply, hz i hi, map_smul]
end Formalism.CohomologicalDescent.LP
