-- Prove2me | Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:28:24.381164+00:00
-- url     : https://prove2.me/theorems/1c2750f2-5b48-45b9-b61a-bf9b1c3464ea
-- title:
--   Ext Map Comp
-- statement:
--   Definitions and structural lemmas for Ext Map Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ExtFunctor
variable {m : ℕ}
def wedgeLin (k : Fin m) : Ext m →ₗ[ℂ] Ext m where
  toFun := wedge k
  map_add' v w := by funext S; simp only [wedge, Pi.add_apply]; split_ifs <;> ring
  map_smul' c w := by
    funext S; simp only [wedge, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
def wedgeVec (v : Fin m → ℂ) : Ext m →ₗ[ℂ] Ext m := ∑ k, v k • wedgeLin k
end GlobalTheory.ExtFunctor
end


