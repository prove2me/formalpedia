-- Prove2me | Definitions.hex_ad.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualPtsOfPlane
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualPtsOfPlane
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:08:31.670373+00:00
-- url     : https://prove2.me/theorems/add85c46-b1a7-42ce-a738-c3872d440e22
-- title:
--   PDual Pts Of Plane
-- statement:
--   Definitions and structural lemmas for PDual Pts Of Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualPtsOfPlane.lean

import Mathlib
import Definitions.hex_cf.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_DualProjApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial Matrix NumberField
noncomputable section
namespace DualPointsOfPlane
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F : HermLattice K i}
  {T : Type} [Fintype T] [DecidableEq T]
def formPoly (b : Module.Basis T ℤ (dualLattice F)) (p : Σ _ : Unit, T) : MvPolynomial (Fin i) K :=
  ∑ j, C ((b p.2 : Fin i → K) j) * X j
end DualPointsOfPlane
end
end GroundTheory.Heights₂.Heights


