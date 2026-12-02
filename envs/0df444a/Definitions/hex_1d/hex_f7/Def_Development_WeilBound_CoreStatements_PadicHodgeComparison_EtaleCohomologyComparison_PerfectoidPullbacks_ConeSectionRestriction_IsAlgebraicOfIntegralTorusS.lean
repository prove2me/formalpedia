-- Prove2me | Definitions.hex_1d.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsAlgebraicOfIntegralTorusS
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsAlgebraicOfIntegralTorusS
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:29.278954+00:00
-- url     : https://prove2.me/theorems/1df7754e-0239-5ddf-996f-d5c4edbaf9dc
-- title:
--   Is Algebraic Of Integral Torus S
-- statement:
--   Definitions and structural lemmas for Is Algebraic Of Integral Torus S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/IsAlgebraicOfIntegralTorusS.lean

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_2e.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoordsStatement
import Definitions.hex_01.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusCoordinateIsUnitStatement
import Definitions.hex_e9.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialMemRangeStatement
import Definitions.hex_ea.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationFiniteStatement
import Definitions.hex_ab.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicOverTorusOfIntegralStatement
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {N d e : ℕ} (i : X ⟶ PSpace K N)
  (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K) (hy : ∀ k, (y k).IsHomogeneous e) {V : X.Opens}
  (hV : V ≤ ⨅ k, i ⁻¹ᵁ Proj.basicOpen (grK K N) (y k))
end CrystallineSemistableComparison.Pb


