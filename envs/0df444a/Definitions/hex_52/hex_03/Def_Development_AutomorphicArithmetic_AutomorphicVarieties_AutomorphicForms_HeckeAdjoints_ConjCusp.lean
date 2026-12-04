-- Prove2me | Definitions.hex_52.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_ConjCusp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_ConjCusp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:42:40.573854+00:00
-- url     : https://prove2.me/theorems/5203d929-070c-5dfb-9bab-c8d76d0bbbde
-- title:
--   Conj Cusp
-- statement:
--   Definitions and structural lemmas for Conj Cusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/ConjCusp.lean

import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_6f.hex_0e.Thm_UpperTheory_V_Af_Gk_conjFn_conjFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Af.Gk.conjFn_conjFn


set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host UpperTheory.V UpperTheory.V.TR UpperTheory.V.Af.Gk
noncomputable section
namespace UpperTheory.V.Af.Gk
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
def conjOp : Module.End ℂ (Sm E a) →+* Module.End ℂ (Sm E a) where
  toFun z := (conjFn E a).toLinearMap ∘ₛₗ (z ∘ₛₗ (conjFn E a).toLinearMap)
  map_one' := LinearMap.ext fun φ => conjFn_conjFn φ
  map_mul' x y := LinearMap.ext fun φ => by
    change conjFn E a (x (y (conjFn E a φ))) = conjFn E a (x (conjFn E a (conjFn E a (y (conjFn E a φ)))))
    rw [conjFn_conjFn]
  map_zero' := LinearMap.ext fun φ => map_zero (conjFn E a)
  map_add' x y := LinearMap.ext fun φ => map_add (conjFn E a) _ _
end UpperTheory.V.Af.Gk


