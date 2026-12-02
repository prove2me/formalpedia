-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwFInj.ex_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T14:04:04.44839+00:00
-- url     : https://prove2.me/submissions/7fea7307-404d-4f75-967e-2ce7cedcfbb4

import Definitions.hex_4f.hex_eb.Def_Development_EtaleCohomology_TateTwists_GenConnPf
import Definitions.hex_9c.hex_8e.Def_Development_EtaleCohomology_TateTwists_TwFGenInjPf
import Theorems.hex_94.hex_53.Thm_LateralTheory_EtaleFoundations_TwFInj_pow_mod_eq
import Theorems.hex_bc.hex_72.Thm_LateralTheory_EtaleFoundations_TwFInj_unit_unique
import Theorems.hex_a6.hex_64.Thm_LateralTheory_EtaleFoundations_TwFInj_ex_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwFInj
variable {q : ℕ} [NeZero q] {B : Type} [CommRing B] {k : Type} [Field k] (π : B →+* k) {z : k}
  (hz : IsPrimitiveRoot z q)
namespace LateralTheory.EtaleFoundations.TwFInj
theorem _root_.solution {ζ ξ : Prim q B} {a : (ZMod q)ˣ} (h : ξ.1 = ζ.1 ^ (a : ZMod q).val) :
    ex π hz ξ = ex π hz ζ * a := by
  apply unit_unique hz
  rw [← ex_spec, h, map_pow, ex_spec π hz ζ, ← pow_mul, Units.val_mul, ZMod.val_mul, ← pow_mod_eq hz]
end LateralTheory.EtaleFoundations.TwFInj
