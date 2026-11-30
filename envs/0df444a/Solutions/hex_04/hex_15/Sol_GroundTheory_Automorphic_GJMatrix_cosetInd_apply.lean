-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.cosetInd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:09:20.443085+00:00
-- url     : https://prove2.me/submissions/4a64aad5-b11c-4c70-8e19-8dcb9038ed48

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable {X : Type*} [AddCommGroup X]
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution (H : AddSubgroup X) (a x : X) [Decidable (x - a ∈ H)] :
    cosetInd H a x = if x - a ∈ H then 1 else 0 := by
  unfold cosetInd
  congr 1
end GroundTheory.Automorphic.GJMatrix
