-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_basis_ne_ed19a550c38e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:15.783423+00:00
-- url     : https://prove2.me/submissions/70ee8781-dd51-454a-8df3-772a96797d7a

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords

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
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
theorem _root_.solution {D T k : Type} [AddCommGroup D] [AddCommGroup k] (b : Module.Basis T ℤ D) (L : D →+ k)
    {φ : D} (hφ : L φ ≠ 0) : ∃ t, L (b t) ≠ 0 := by
  by_contra! h
  apply hφ
  have h1 : L.toIntLinearMap = 0 := b.ext fun t => h t
  exact LinearMap.congr_fun h1 φ
end GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
