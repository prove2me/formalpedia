-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcResidueExample_halfBasis_apply_2282c4c66640
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:59.24998+00:00
-- url     : https://prove2.me/submissions/93375404-cf59-4f2e-b226-c6fbb23676f9

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue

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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcResidueExample
open DualTopSimpleSubExample DualStackedExcExample
namespace GroundTheory.Heights₂.Heights.DualStackedExcResidueExample
theorem _root_.solution (t : Unit) : halfBasis t = halfDual := by
  simp [halfBasis]
end GroundTheory.Heights₂.Heights.DualStackedExcResidueExample
