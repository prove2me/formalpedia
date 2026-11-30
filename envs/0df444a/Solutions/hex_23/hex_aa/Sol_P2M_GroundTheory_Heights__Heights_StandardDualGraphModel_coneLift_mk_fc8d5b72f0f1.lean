-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StandardDualGraphModel_coneLift_mk_fc8d5b72f0f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:42:10.146318+00:00
-- url     : https://prove2.me/submissions/4e4c246e-e22e-473a-9c38-c0a3919e6ab7

import Mathlib
import Definitions.hex_24.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_DualStdModelField
import Definitions.hex_ff.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdImageBot
import Definitions.hex_3e.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdGraphModel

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StandardDualGraphModel
open StandardDualImageBottom
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T]
omit [Fintype T]
namespace GroundTheory.Heights₂.Heights.StandardDualGraphModel
theorem _root_.solution (b : Module.Basis T ℤ (dualLattice (HermLattice.standard K i))) (f : MRing (dualBlocks T)) :
    coneLift b (Ideal.Quotient.mk _ f) = mConeMap (dualLatticeCoord b) f :=
  rfl
end GroundTheory.Heights₂.Heights.StandardDualGraphModel
