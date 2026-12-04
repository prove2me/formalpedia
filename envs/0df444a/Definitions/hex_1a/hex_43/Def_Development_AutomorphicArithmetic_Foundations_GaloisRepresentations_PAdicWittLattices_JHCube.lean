-- Prove2me | Definitions.hex_1a.hex_43.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_JHCube
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_JHCube
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:43:43.690604+00:00
-- url     : https://prove2.me/theorems/1a437fcd-157d-59a1-b274-8bdc103b669b
-- title:
--   JHCube
-- statement:
--   Definitions and structural lemmas for JHCube, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/JHCube.lean

import Definitions.hex_2f.hex_27.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CechCubeBaseChange_BcSumSingle
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_OmegaPullSCompRight
import Definitions.hex_36.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_Leaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC UpperTheory.Gal.G3.HN
section
variable {k k' : Type} [CommRing k] [CommRing k'] [Algebra k k'] {J : Type}
  (e : Module.Basis J k k')
end


