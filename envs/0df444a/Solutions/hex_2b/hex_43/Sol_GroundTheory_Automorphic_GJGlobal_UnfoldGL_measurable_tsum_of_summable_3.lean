-- Prove2me | solution 3 for GroundTheory.Automorphic.GJGlobal.UnfoldGL.measurable_tsum_of_summable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:36:18.578518+00:00
-- url     : https://prove2.me/submissions/70bb3f36-12a4-4bde-9f67-1f9c94a57bbf

import Mathlib
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Definitions.hex_83.hex_9b.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField Filter Topology
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
theorem solution {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℂ} (hf : ∀ i, Measurable (f i)) (hs : ∀ x, Summable fun i => f i x) :
    Measurable fun x => ∑' i, f i x := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
