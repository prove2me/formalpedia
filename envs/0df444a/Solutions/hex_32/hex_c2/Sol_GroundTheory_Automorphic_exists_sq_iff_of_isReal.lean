-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_sq_iff_of_isReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:56:55.122253+00:00
-- url     : https://prove2.me/submissions/bad7180d-6189-4424-be48-54798f7cb803

import Mathlib
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open NumberField IsDedekindDomain GroundTheory.Global Filter
open NumberField.InfinitePlace.Completion
variable {K : Type*} [Field K] {v : InfinitePlace K}
namespace GroundTheory.Automorphic
theorem _root_.solution (hv : v.IsReal) (x : v.Completion) :
    (∃ r, r ^ 2 = x) ↔ 0 ≤ ringEquivRealOfIsReal hv x := by
  set e := ringEquivRealOfIsReal hv
  constructor
  · rintro ⟨r, rfl⟩
    rw [map_pow]
    positivity
  · intro h
    exact ⟨e.symm (Real.sqrt (e x)), by rw [← map_pow, Real.sq_sqrt h, e.symm_apply_apply]⟩
end GroundTheory.Automorphic
