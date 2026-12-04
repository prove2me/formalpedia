-- Prove2me | Definitions.hex_90.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_CommonEigenvectors_KillPoly
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_CommonEigenvectors_KillPoly
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:23.164316+00:00
-- url     : https://prove2.me/theorems/90628f30-9345-5d50-88b4-baf8de905dbc
-- title:
--   Kill Poly
-- statement:
--   Definitions and structural lemmas for Kill Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/CommonEigenvectors/KillPoly.lean

import Mathlib
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_bc.hex_7e.Def_Development_WeilBound_SimpleEigenvalues_SimpleEigenvalueExtension_SimEig
import Definitions.hex_42.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IntegralityNearIdentity_ExistsContDiffEventuallyEq
import Definitions.hex_6b.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PolynomialKilling_KillPoly4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
namespace PositivityTheory.Rg.Rs.JKillPoly
def tr {G : Type} [Group G] (a : ℝ → G) (t : ℝ) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun F g := F (a t * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end JKillPoly
end PositivityTheory.Rg.Rs
end


