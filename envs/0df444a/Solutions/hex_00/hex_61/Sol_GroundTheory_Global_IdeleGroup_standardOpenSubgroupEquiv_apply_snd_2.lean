-- Prove2me | solution 2 for GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:47.288511+00:00
-- url     : https://prove2.me/submissions/f3e9cd96-e40e-4224-9ab9-87885f789857

import Mathlib
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain Topology
open scoped NumberField.AdeleRing
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
theorem solution (x : standardOpenSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (standardOpenSubgroupEquiv K x).2 v = localIntegerUnit v x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold standardOpenSubgroupEquiv; try unfold localIntegerUnit; first | rfl | simp_all | ring | omega | grind | aesop)
