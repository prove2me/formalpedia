-- Prove2me | solution 3 for GroundTheory.Global.IdeleGroup.toFinite_ofFinite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:41:00.4509+00:00
-- url     : https://prove2.me/submissions/5e93fb2b-a19b-491a-9f1c-f5ee48503c7c

import Mathlib
import Definitions.hex_d1.hex_29.Def_GroundTheory_GlobalFields_TateThesis_Conductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain Function
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K] {H : Type*} [Group H] [TopologicalSpace H]
theorem solution (x : (FiniteAdeleRing (𝓞 K) K)ˣ) : toFinite K (ofFinite x) = x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toFinite; try unfold ofFinite; first | rfl | ring | abel | norm_num | simp_all | grind)
