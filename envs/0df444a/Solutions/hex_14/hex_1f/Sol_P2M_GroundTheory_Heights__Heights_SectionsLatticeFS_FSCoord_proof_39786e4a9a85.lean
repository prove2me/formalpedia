-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_FSCoord_proof_39786e4a9a85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:40:55.328527+00:00
-- url     : https://prove2.me/submissions/90d0cf57-4876-4f28-a64b-4ca3a0d0c00f

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_3a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSCoord
import Theorems.hex_ce.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_resM_polySection_9b0a6eca311b
import Theorems.hex_25.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_evalAtPoint_fracOn_0222c57071f3
import Theorems.hex_68.hex_59.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_fibreMk_9a89b97e06ec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
namespace FSCoord
theorem _root_.solution : FSCoord.Statement.{u} := by
  intro A _ N n ρ P hP x j hj
  have hp := point_mem_stdOpen x hj
  have hg := (germM_resM (X := (self A N).X) (le_top : ProjSpace.stdOpen A N j ≤ ⊤) hp
      (polySection hP : ((preMod (self A N).X).obj (twistN A N n)).obj (op ⊤))).symm.trans
    ((congrArg (germM (X := (self A N).X) hp) (resM_polySection hP j)).trans (germM_smul hp _ _))
  have hv : (self A N).evalGlobalSection (twistN A N n) x (polySection hP) =
      fibreMk _ ((self A N).evalAtPoint x) 1
        (germR (X := (self A N).X) hp (fracOn hP j) • germM (X := (self A N).X) hp (stdFrame A j n)) :=
    congrArg (fibreMk _ ((self A N).evalAtPoint x) 1) hg
  have key := (congrArg (fibreEquivComplex ((self A N).evalAtPoint x) hp
      (isBasisOn_frame (A := A) j n)) hv).trans
    ((fibreEquivComplex_fibreMk hp (isBasisOn_frame (A := A) j n) _).trans (evalAtPoint_fracOn x hp hP))
  exact (congrArg (· * x.1.rep j ^ n) key).trans (div_mul_cancel₀ _ (pow_ne_zero _ hj))
end FSCoord
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
