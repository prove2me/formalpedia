-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.GenIsoSurjRootPf.unit_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:57:21.079153+00:00
-- url     : https://prove2.me/submissions/5a505350-a26f-4975-8f90-8c8b13a8ba61

import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
import Definitions.hex_8d.hex_b0.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorRestrictionAndRootChangeH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjRootPf
namespace LateralTheory.EtaleFoundations.GenIsoSurjRootPf
theorem _root_.solution {U : Scheme.{0}} (s : Γ(U, ⊤)) : ∀ (O : U.Opens) (h : O ≤ ⊤), O = U.basicOpen s →
    IsUnit (U.presheaf.map (homOfLE h).op s) := by
  rintro O h rfl
  exact RingedSpace.isUnit_res_basicOpen U.toRingedSpace s
end LateralTheory.EtaleFoundations.GenIsoSurjRootPf
