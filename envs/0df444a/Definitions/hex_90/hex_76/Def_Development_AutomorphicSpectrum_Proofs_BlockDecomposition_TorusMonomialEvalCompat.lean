-- Prove2me | Definitions.hex_90.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialEvalCompat
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialEvalCompat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:03:42.274154+00:00
-- url     : https://prove2.me/theorems/9076cba1-7c58-5391-9c41-7de66554fba6
-- title:
--   Torus Monomial Eval Compat
-- statement:
--   Definitions and structural lemmas for Torus Monomial Eval Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_7b.hex_25.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.GeoTorus
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ}
def bS {m : ℕ} (S : Finset (Fin m)) (j : ℕ) (k : Fin m) : ℕ := if k ∈ S then j else 0
end GlobalTheory.CompanionTheory.GeoTorus


