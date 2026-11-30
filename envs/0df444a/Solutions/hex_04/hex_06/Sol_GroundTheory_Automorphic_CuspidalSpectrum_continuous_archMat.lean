-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.continuous_archMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:06.767731+00:00
-- url     : https://prove2.me/submissions/95e1ce8c-9847-471f-8e05-74b873b6a520

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution : Continuous (archMat K n) := by
  change Continuous fun M : Matrix (Fin n) (Fin n) 𝔸[K] =>
    archMatrixEquiv K n (M.map fun a => a.1)
  exact (continuous_archMatrixEquiv K n).comp (continuous_id.matrix_map continuous_fst)
end GroundTheory.Automorphic.CuspidalSpectrum
