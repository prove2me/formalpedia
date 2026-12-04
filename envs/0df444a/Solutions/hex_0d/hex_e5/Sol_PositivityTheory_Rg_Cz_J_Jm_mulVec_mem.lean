-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.Jm_mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:02:47.853474+00:00
-- url     : https://prove2.me/submissions/ffe49073-1949-4721-b7a3-0aeea41e4082

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
import Definitions.hex_91.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_MatrixConjugateSums_Summand
import Theorems.hex_56.hex_fc.Thm_PositivityTheory_Rg_Cz_J_Jm_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {I G : Type} [Fintype I] [DecidableEq I] (T : G → Matrix I I ℂ)
variable {T}
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution (S : Submodule ℂ (EuclideanSpace ℂ I)) (w : Fin (Module.finrank ℂ S) → ℂ) :
    WithLp.toLp 2 (Jm S *ᵥ w) ∈ S := by
  rw [Jm_mulVec, WithLp.toLp_ofLp]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (stdOrthonormalBasis ℂ S k).2
end PositivityTheory.Rg.Cz.J
