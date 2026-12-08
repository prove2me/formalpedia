-- Prove2me | solution 3 for GroundTheory.Automorphic.Reduction.mem_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:22:02.480945+00:00
-- url     : https://prove2.me/submissions/577537f2-2603-476d-83c9-0d258a87acae

import Mathlib
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_5f.hex_29.Def_GroundTheory_GlobalFields_IdeleGroups_UnitBound
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] {n : ℕ}
variable [NumberField K]
theorem solution {k : AdelicGLn.AdelicGL K n} :
    k ∈ maxCompact ↔ (∀ w, infAt w k ∈ archCompact w) ∧
      ∀ v, finAt v k ∈ GLnLocal.integralGL (v.adicCompletion K) n := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold maxCompact; try unfold infAt; try unfold archCompact; first | tauto | simp_all | grind | aesop)
