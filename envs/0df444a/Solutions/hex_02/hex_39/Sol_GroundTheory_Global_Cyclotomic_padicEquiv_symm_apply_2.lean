-- Prove2me | solution 2 for GroundTheory.Global.Cyclotomic.padicEquiv_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:33.595813+00:00
-- url     : https://prove2.me/submissions/bf80af1b-6746-44df-99ec-e01f91466f58

import Mathlib
import Definitions.hex_41.hex_cb.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Character
import Definitions.hex_44.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ContinuousToZModPow
import Definitions.hex_75.hex_5d.Def_GroundTheory_GlobalFields_CyclotomicCharacters_ProfinitePadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open scoped GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Cyclotomic
open GroundTheory.LocalField.Abstract
theorem solution (x : ∀ q : Nat.Primes, ℤ_[q]) :
    padicEquiv.symm x = ofPadics x := by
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
  | (try unfold padicEquiv.symm; try unfold ofPadics; first | rfl | simp_all | ring | omega | grind | aesop)
