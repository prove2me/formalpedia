-- Prove2me | solution 1 for PositivityTheory.Sph.M2.Chart.exists_leftInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:03:36.006766+00:00
-- url     : https://prove2.me/submissions/92280538-4d05-4798-ab85-abea4a00c02e

import Definitions.hex_1e.hex_70.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocModSt
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_9c.hex_71.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemIntGLIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.Chart
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal PositivityTheory.ThKH.Iwas
variable {L : Type} [Field L] {c : L →+* L} {β : Type} [Fintype β] [DecidableEq β]
namespace PositivityTheory.Sph.M2.Chart
theorem _root_.solution {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Y : Matrix ι κ L}
    (hY : ∀ z, Y *ᵥ z = 0 → z = 0) : ∃ R : Matrix κ ι L, R * Y = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' Y) (LinearMap.ker_eq_bot'.2 hY)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
end PositivityTheory.Sph.M2.Chart
