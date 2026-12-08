-- Prove2me | solution 3 for GroundTheory.Global.finitePlaceIncl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:50.575844+00:00
-- url     : https://prove2.me/submissions/feb6d75d-0a00-46a9-b579-c143144637f5

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
theorem solution (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    finitePlaceIncl v x = finiteAdeleInr (finiteAdeleSingleAdd v x) := by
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
  | (try unfold finitePlaceIncl; try unfold finiteAdeleInr; try unfold finiteAdeleSingleAdd; first | rfl | simp_all | ring | omega | grind | aesop)
