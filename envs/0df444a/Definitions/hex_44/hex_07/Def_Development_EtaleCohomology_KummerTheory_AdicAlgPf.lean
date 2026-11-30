-- Prove2me | Definitions.hex_44.hex_07.Def_Development_EtaleCohomology_KummerTheory_AdicAlgPf
-- name    : Development_EtaleCohomology_KummerTheory_AdicAlgPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:22:37.9792+00:00
-- url     : https://prove2.me/theorems/44070e9d-e639-50c0-94a5-8b8b8acb4b18
-- title:
--   Adic Alg Pf
-- statement:
--   Definitions and structural lemmas for Adic Alg Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicAlgPf.lean

import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
namespace LateralTheory.KummerTheory
section Alg
variable (l : ℕ) [Fact l.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[l] M]
end Alg
def levH (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ) (k : ℕ) : Hl l E n i →+ Ht (l ^ k) E n i where
  toFun x := lev l x k
  map_zero' := rfl
  map_add' _ _ := rfl
end LateralTheory.KummerTheory


