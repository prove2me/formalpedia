-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_linPointMap_graphSecond_9cd6f271339f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:44.778743+00:00
-- url     : https://prove2.me/submissions/94d7ed1f-4c4a-4fd7-9fb0-b5a446cf0ba3

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
import Theorems.hex_9b.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_second_61aadcd9a444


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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {m : ℕ} (α : T → k) (M : T → Fin m → k) (t : T) :
    linPointMap α M (graphSecond t) = ellForm M t :=
  LinPrimeExample.linPointMap_second α M t
end GroundTheory.Heights₂.Heights.LinearPrimeSection
