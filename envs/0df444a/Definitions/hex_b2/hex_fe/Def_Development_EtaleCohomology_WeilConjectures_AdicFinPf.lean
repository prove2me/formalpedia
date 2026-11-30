-- Prove2me | Definitions.hex_b2.hex_fe.Def_Development_EtaleCohomology_WeilConjectures_AdicFinPf
-- name    : Development_EtaleCohomology_WeilConjectures_AdicFinPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:55.003551+00:00
-- url     : https://prove2.me/theorems/b2fe9ace-eafd-5a09-822a-effee81d0cf6
-- title:
--   Adic Fin Pf
-- statement:
--   Definitions and structural lemmas for Adic Fin Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.EtC
namespace LateralTheory.EWeil.AdicFinPf
variable (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ)
instance neZeroPow (k : ℕ) : NeZero (l ^ k) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
def levHom (k : ℕ) : Hl l E n i →+ Ht (l ^ k) E n i where
  toFun x := LateralTheory.KummerTheory.lev l x k
  map_zero' := rfl
  map_add' _ _ := rfl
end LateralTheory.EWeil.AdicFinPf


