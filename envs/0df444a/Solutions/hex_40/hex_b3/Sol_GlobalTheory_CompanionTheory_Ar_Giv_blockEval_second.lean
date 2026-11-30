-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.blockEval_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:48:44.280466+00:00
-- url     : https://prove2.me/submissions/5ae21f7c-4dc2-445f-984c-1b7cb33ebc77

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
variable {T : Type} [Fintype T]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {R : Type} [CommRing R] (P Q : T → R) (t : T) :
    blockEval P Q (graphSecond t) = Q t := by
  simp [blockEval, graphSecond, blockVal]
end GlobalTheory.CompanionTheory.Ar.Giv
