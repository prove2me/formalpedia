-- Prove2me | solution 3 for GroundTheory.Global.normalizedAbv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:43.117725+00:00
-- url     : https://prove2.me/submissions/7fec84c3-b08e-460a-9a71-06d268469eeb

import Mathlib
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open scoped WithZero
open GroundTheory GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
theorem solution (x : v.adicCompletion K) : normalizedAbv v x = ‖x‖ := by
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
  | (try unfold normalizedAbv; first | rfl | simp_all | ring | omega | grind | aesop)
