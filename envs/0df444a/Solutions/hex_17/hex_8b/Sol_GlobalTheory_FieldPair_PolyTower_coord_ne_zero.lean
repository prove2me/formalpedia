-- Prove2me | solution 1 for GlobalTheory.FieldPair.PolyTower.coord_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:07:46.702566+00:00
-- url     : https://prove2.me/submissions/97228486-ff41-4325-9fb3-c15531e16250

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Theorems.hex_7c.hex_34.Thm_GlobalTheory_FieldPair_PolyTower_coe_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
open GlobalTheory.FieldPair.PolyTower
variable (R : Subring K) [IsLocalRing R] (r : ℕ)
namespace GlobalTheory.FieldPair.PolyTower
theorem _root_.solution (i : Fin r) : coord R r i ≠ 0 := by
  intro h
  have e := congrArg Subtype.val h
  rw [coord, coe_algebraMap] at e
  exact MvPolynomial.X_ne_zero i ((IsFractionRing.to_map_eq_zero_iff).1 e)
end GlobalTheory.FieldPair.PolyTower
