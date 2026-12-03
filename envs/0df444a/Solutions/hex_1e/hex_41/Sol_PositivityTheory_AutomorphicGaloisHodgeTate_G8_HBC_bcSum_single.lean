-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.bcSum_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:46:15.274155+00:00
-- url     : https://prove2.me/submissions/4b6464e8-713d-4c58-87b5-c60733d72157

import Mathlib
import Definitions.hex_50.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HodgeBC_map
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_2f.hex_27.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CechCubeBaseChange_BcSumSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8 PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
variable {k k' : Type} [CommRing k] [CommRing k'] [Algebra k k'] {J : Type} (e : Module.Basis J k k')
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k' N]
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
theorem _root_.solution (ψ : M →ₛₗ[algebraMap k k'] N) (j : J) (m : M) :
    bcSum e ψ (Finsupp.single j m) = e j • ψ m :=
  Finsupp.liftAddHom_apply_single _ j m
end PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
