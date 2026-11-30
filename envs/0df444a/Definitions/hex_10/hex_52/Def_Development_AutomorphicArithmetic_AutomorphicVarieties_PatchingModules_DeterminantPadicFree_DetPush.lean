-- Prove2me | Definitions.hex_10.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DetPush
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DetPush
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:01.783128+00:00
-- url     : https://prove2.me/theorems/105234d5-d9b4-561c-baeb-cd908df78874
-- title:
--   Det Push
-- statement:
--   Definitions and structural lemmas for Det Push, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/DetPush.lean

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_69.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ExtFree
import Definitions.hex_b6.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ZlUniq
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
def ddJ {A B : Type} [CommRing A] [CommRing B] (g : ℕ) (j : A →+* B) : DD A g →+* DD B g where
  toFun d := ⟨j d.a, fun i => j (d.ep i), fun i => j (d.ep' i), j d.eta⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp
def ddP {A B : Type} [CommRing A] [CommRing B] (g : ℕ) (p : B →+ A) : DD B g →+ DD A g where
  toFun d := ⟨p d.a, fun i => p (d.ep i), fun i => p (d.ep' i), p d.eta⟩
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp


